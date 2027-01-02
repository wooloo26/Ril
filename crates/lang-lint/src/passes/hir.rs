//! HIR lint pass: full-AST resolution-based unused/dead-code/shadowing/import hygiene checks.
//!
//! Uses full HIR `resolutions()` (including `meta if`/`meta match` pruned branches,
//! and `|> Proof(...)` guards) so compile-time pruned branches NEVER cause false unused warnings.

use std::collections::{BTreeMap, BTreeSet};

use lang_hir::{DefinitionId, DefinitionKind, Program, Resolution};
use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, Span},
};
use lang_syntax::macro_syntax::MacroExpression;
use lang_syntax::syntax::{
    Ast, Expr, ExprId, Import, ImportTarget, Mode, Pattern, PatternId, StmtId, StmtKind, Type,
    TypeDefinition, Visibility,
};
use lang_syntax::visit::{AstVisitor, walk_path};

use crate::{
    LintContext,
    passes::util::{HirEnv, line_removal_span},
    registry,
};

pub fn run(ctx: &mut LintContext<'_>) {
    let Some(hir) = ctx.hir else {
        return;
    };

    // Build full set of referenced DefinitionIds across the entire HIR program.
    let mut referenced_defs: BTreeSet<DefinitionId> = BTreeSet::new();
    let mut ref_spans_by_file: BTreeMap<FileId, Vec<(Span, Resolution)>> = BTreeMap::new();
    for (&span, &res) in hir.resolutions() {
        if let Some(def) = res.definition()
            && hir.definition(def).name.span != span
        {
            referenced_defs.insert(def);
        }
        ref_spans_by_file
            .entry(span.file)
            .or_default()
            .push((span, res));
    }

    let mut static_imports: BTreeMap<FileId, BTreeSet<&str>> = BTreeMap::new();
    for (site, root, definition) in hir.template_helper_references() {
        referenced_defs.insert(definition);
        static_imports.entry(site.file).or_default().insert(root);
    }

    // Private shape-specific workers are selected by the checked call
    // even when the source module contains no calls to its public join.
    for (id, def) in hir.definitions() {
        if hir.is_stdlib_file(def.name.span.file)
            && ctx.is_target_file(def.name.span.file)
            && hir
                .intrinsic(id)
                .is_some_and(lang_hir::Intrinsic::is_structured_join)
        {
            for input in lang_hir::JoinInput::ALL {
                referenced_defs.extend(hir.join_worker(id, input));
            }
        }
    }

    if ctx.may_fire(&registry::SHADOWED_DECLARATION) {
        for shadowed in hir.shadowed_declarations() {
            if ctx.is_target_file(shadowed.span.file) {
                ctx.report(
                    &registry::SHADOWED_DECLARATION,
                    shadowed.span,
                    format!("name `{}` shadows {}", shadowed.name, shadowed.reason),
                );
            }
        }
    }

    let file_ids: Vec<FileId> = ctx.target_files.iter().copied().collect();
    for file_id in file_ids {
        let Some(file) = hir.files().find(|f| f.id == file_id) else {
            continue;
        };
        let ast = file.ast.clone();
        let src = file.source_text();
        let is_executable = file.kind == lang_syntax::parser::FileKind::Executable;

        let file_path = file.path.to_string_lossy().replace('\\', "/");
        let reexported_pub_defs = collect_reexported_pub_defs(hir, file_id);
        let file_refs = ref_spans_by_file
            .get(&file_id)
            .map_or(&[][..], Vec::as_slice);
        let env = HirEnv {
            hir,
            file_id,
            ast: &ast,
            src,
            file_refs,
            file_path: &file_path,
            static_imports: static_imports.get(&file_id),
            reexported_pub_defs: &reexported_pub_defs,
            suppress_unused: false,
        };
        check_imports_in_block(ctx, env, &ast.items, &referenced_defs);
        check_type_qualifications(ctx, env);
        check_module_type_imports(ctx, env);

        let mut outer_live: BTreeMap<String, Span> = BTreeMap::new();
        for &stmt_id in &ast.items {
            walk_stmt(
                ctx,
                env,
                stmt_id,
                is_executable,
                false,
                &referenced_defs,
                &mut outer_live,
            );
        }
    }
}

fn check_type_qualifications(ctx: &mut LintContext<'_>, env: HirEnv<'_>) {
    let rule = &registry::REDUNDANT_TYPE_QUALIFICATION;
    if !ctx.may_fire(rule) {
        return;
    }
    let mut seen = BTreeSet::new();
    for node in env.ast.types_iter() {
        let Type::Named(path) = &node.value else {
            continue;
        };
        let [.., prefix, leaf] = path.segments.as_slice() else {
            continue;
        };
        let Some(Resolution::TypeAndModule(def, _)) = env.hir.resolve(prefix.name.span) else {
            continue;
        };
        if !prefix.arguments.is_empty()
            || env.hir.resolve(path.span).and_then(Resolution::definition) != Some(def)
            || !seen.insert(path.span)
        {
            continue;
        }
        // Only remove the final qualification, retaining any type arguments.
        let span = Span::new(env.file_id, prefix.name.span.end, leaf.name.span.end);
        let name = &prefix.name.value;
        let report = ctx.report(rule, span, format!("`{name}` already denotes this type"));
        if let Some(text) = env.src.get(span.start..span.end)
            && !text.contains("--")
        {
            report.with_fix(Fix {
                id: format!("{}:{}:{}", rule.id, env.file_id.0, span.start),
                title: format!("Use `{name}` as the type"),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(span, "")],
                delta: None,
            });
        }
    }
}

fn check_module_type_imports(ctx: &mut LintContext<'_>, env: HirEnv<'_>) {
    let rule = &registry::REDUNDANT_MODULE_TYPE_IMPORT;
    if !ctx.may_fire(rule) {
        return;
    }
    let imports = env.ast.items.iter().filter_map(|&id| {
        let stmt = env.ast.stmt(id);
        let StmtKind::Import(imp) = &stmt.value.kind else {
            return None;
        };
        (imp.file.is_some() && imp.modules.is_empty()).then_some((stmt, imp))
    });
    let modules: BTreeSet<_> = imports
        .clone()
        .filter_map(|(_, imp)| {
            let ImportTarget::Module(alias) = &imp.target else {
                return None;
            };
            let name = alias
                .as_ref()
                .map(|n| n.value.clone())
                .or_else(|| default_module_alias(imp))?;
            Some((module_path_key(imp), name))
        })
        .collect();
    if modules.is_empty() {
        return;
    }
    let scope = env.hir.module_scope(env.file_id);
    let entries = env.hir.scope_entries(scope);
    for (stmt, imp) in imports {
        let ImportTarget::Items(items) = &imp.target else {
            continue;
        };
        if stmt.value.visibility != Visibility::Private {
            continue;
        }
        for (i, (item, alias)) in items.iter().enumerate() {
            let name = &alias.as_ref().unwrap_or(item).value;
            if !modules.contains(&(module_path_key(imp), name.clone()))
                || !entries.iter().any(|(bound, res, _)| {
                    bound == name
                        && matches!(res, Resolution::TypeAndModule(def, module)
                        if env.hir.file_module_type(*module) == Some(*def))
                })
            {
                continue;
            }
            let report = ctx.report(
                rule,
                item.span,
                format!("the module import already binds type `{name}`"),
            );
            let end = alias.as_ref().unwrap_or(item).span.end;
            let remove = if let Some((next, _)) = items.get(i + 1) {
                Span::new(env.file_id, item.span.start, next.span.start)
            } else if let Some((prev, alias)) = i.checked_sub(1).and_then(|j| items.get(j)) {
                Span::new(env.file_id, alias.as_ref().unwrap_or(prev).span.end, end)
            } else if is_standalone_line(env.src, stmt.span) {
                line_removal_span(env.src, stmt.span)
            } else {
                continue;
            };
            if env
                .src
                .get(remove.start..remove.end)
                .is_some_and(|s| !s.contains("--"))
            {
                report.with_fix(Fix {
                    id: format!("{}:{}:{}", rule.id, env.file_id.0, item.span.start),
                    title: format!("Remove redundant import of `{name}`"),
                    safety: FixSafety::Safe,
                    kind: FixKind::Lint,
                    is_preferred: true,
                    is_organize_imports: true,
                    edits: vec![TextEdit::new(remove, "")],
                    delta: None,
                });
            }
        }
    }
}

fn is_prelude_exempt_stdlib_file_hir(hir: &Program, file_id: FileId, file_path: &str) -> bool {
    if hir.is_core_file(file_id) || hir.scope_file(hir.prelude_scope()) == file_id {
        return true;
    }
    file_path == "std/core.ril"
        || file_path.ends_with("/std/core.ril")
        || file_path == "std/prelude.ril"
        || file_path.ends_with("/std/prelude.ril")
}

fn is_standalone_line(src: &str, span: Span) -> bool {
    let bytes = src.as_bytes();
    let Some(body) = src.get(span.start..span.end) else {
        return false;
    };
    if body.contains('\n') || body.contains("--") {
        return false;
    }
    let mut i = span.start;
    while i > 0 {
        i -= 1;
        match bytes.get(i) {
            Some(b'\n') | None => break,
            Some(b' ' | b'\t') => {}
            Some(_) => return false,
        }
    }
    let mut j = span.end;
    while let Some(&b) = bytes.get(j) {
        match b {
            b'\n' => break,
            b'\r' if bytes.get(j + 1) == Some(&b'\n') => break,
            b' ' | b'\t' => j += 1,
            _ => return false,
        }
    }
    true
}

fn is_prelude_reexported_item(module: &str, name: &str) -> bool {
    match module {
        "core" => matches!(
            name,
            "Effect"
                | "I8"
                | "I16"
                | "I32"
                | "I64"
                | "InBounds"
                | "Len"
                | "LenEquals"
                | "Nat"
                | "NonEmpty"
                | "NonZero"
                | "Orderable"
                | "Ordering"
                | "Panic"
                | "Positive"
                | "Pre"
                | "SameLen"
                | "U8"
                | "U16"
                | "U32"
                | "U62"
                | "U64"
                | "WithinLen"
                | "len"
                | "panic"
        ),
        "option" => matches!(name, "None" | "Option" | "Some"),
        "result" => matches!(name, "Err" | "Ok" | "Result"),
        "ctl" => name == "Ctl",
        "float" => name == "Float",
        "set" => name == "Set",
        _ => false,
    }
}

enum RedundantPreludeImport {
    Whole(String),
    Partial {
        module: String,
        redundant: Vec<(String, Span)>,
        kept: Vec<String>,
    },
}

fn classify_redundant_prelude_import(imp: &Import) -> Option<RedundantPreludeImport> {
    if !imp.modules.is_empty() {
        return None;
    }
    let [root, module] = imp.file.as_deref()? else {
        return None;
    };
    if root.value != "std" {
        return None;
    }
    match &imp.target {
        ImportTarget::Module(None)
            if matches!(
                module.value.as_str(),
                "array"
                    | "bytes"
                    | "ctl"
                    | "float"
                    | "int"
                    | "map"
                    | "math"
                    | "meta"
                    | "option"
                    | "result"
                    | "set"
                    | "string"
            ) =>
        {
            Some(RedundantPreludeImport::Whole(format!(
                "std/{}",
                module.value
            )))
        }
        ImportTarget::Items(items) if !items.is_empty() => {
            let mut redundant = Vec::new();
            let mut kept = Vec::new();
            for (name, alias) in items {
                if alias.is_none() && is_prelude_reexported_item(&module.value, &name.value) {
                    redundant.push((name.value.clone(), name.span));
                } else if let Some(a) = alias {
                    kept.push(format!("{} as {}", name.value, a.value));
                } else {
                    kept.push(name.value.clone());
                }
            }
            if redundant.is_empty() {
                None
            } else if kept.is_empty() {
                let label = if let [(single, _)] = redundant.as_slice() {
                    format!("std/{}::{single}", module.value)
                } else {
                    let names: Vec<&str> = redundant.iter().map(|(n, _)| n.as_str()).collect();
                    format!("std/{}::({})", module.value, names.join(", "))
                };
                Some(RedundantPreludeImport::Whole(label))
            } else {
                Some(RedundantPreludeImport::Partial {
                    module: module.value.clone(),
                    redundant,
                    kept,
                })
            }
        }
        _ => None,
    }
}

/// Static locals and unselected branches disappear during expansion. Visit
/// their host paths without treating DSL text or binding names as imports.
struct MacroPaths<'a, 'ast>(&'a mut BTreeSet<&'ast str>);

impl<'ast> AstVisitor<'ast> for MacroPaths<'_, 'ast> {
    fn visit_path(&mut self, ast: &'ast Ast, path: &'ast lang_syntax::syntax::Path) {
        if let Some(first) = path.segments.first() {
            self.0.insert(first.name.value.as_str());
        }
        walk_path(self, ast, path);
    }
}

fn check_imports_in_block(
    ctx: &mut LintContext<'_>,
    env: HirEnv<'_>,
    stmts: &[StmtId],
    referenced_defs: &BTreeSet<DefinitionId>,
) {
    let HirEnv {
        hir,
        file_id,
        ast,
        src,
        file_refs,
        file_path,
        ..
    } = env;
    if !stmts
        .iter()
        .any(|&id| matches!(ast.stmt(id).value.kind, StmtKind::Import(_)))
    {
        return;
    }
    // Expanded calls no longer have a runtime reference to their macro.
    // A template may also refer to an import only in an unselected branch.
    // A possible reference is enough to rule out a destructive import fix.
    let original = hir.file(file_id).original();
    let mut macro_names = env.static_imports.cloned().unwrap_or_default();
    for expression in original.ast.expressions() {
        if let Expr::Macro(expression) = &expression.value {
            let mut paths = MacroPaths(&mut macro_names);
            match expression.as_ref() {
                MacroExpression::Call(call) => {
                    if let Some(locals) = &call.block {
                        paths.visit_stmt_list(&original.ast, locals);
                    }
                    paths.visit_path(&original.ast, &call.path);
                }
                MacroExpression::Block(id) => paths.visit_expr(&original.ast, *id),
                MacroExpression::FunctionBody { path, .. } => paths.visit_path(&original.ast, path),
                MacroExpression::Template(_) | MacroExpression::Splice(_) => {}
            }
        }
    }
    for statement in original.ast.statements() {
        if let StmtKind::Macro(definition) = &statement.value.kind {
            let tokens = original.tokens();
            let start = tokens.partition_point(|token| token.span.start < definition.name.span.end);
            for token in tokens
                .get(start..)
                .unwrap_or_default()
                .iter()
                .take_while(|token| token.span.end <= definition.body.span().end)
            {
                if matches!(token.kind, lang_syntax::lexer::Kind::Ident(_)) {
                    macro_names.insert(token.text(original.source()));
                }
            }
        }
    }
    let mut seen_modules: BTreeMap<(Visibility, String, bool), Span> = BTreeMap::new();
    for &stmt_id in stmts {
        let spanned = ast.stmt(stmt_id);
        let StmtKind::Import(imp) = &spanned.value.kind else {
            continue;
        };
        let vis = spanned.value.visibility;
        let mod_key = module_path_key(imp);
        let is_module_import = matches!(imp.target, ImportTarget::Module(_));

        // `duplicate_import_module`: Ril has no `use M::(self, a)` form, so a module
        // import (`use M`) and a member import (`use M::a`) from the same module are distinct.
        if let Some(&prev_span) = seen_modules.get(&(vis, mod_key.clone(), is_module_import)) {
            if ctx.may_fire(&registry::DUPLICATE_IMPORT_MODULE) {
                let help = if is_module_import {
                    "remove the duplicate module import"
                } else {
                    "combine into a single `use M::(a, b)` import"
                };
                ctx.report(
                    &registry::DUPLICATE_IMPORT_MODULE,
                    spanned.span,
                    format!("duplicate `use` import for module `{mod_key}` in the same scope"),
                )
                .with_label(prev_span, "first imported here")
                .with_help(help);
            }
        } else {
            seen_modules.insert((vis, mod_key.clone(), is_module_import), spanned.span);
        }

        // `redundant_import_alias`
        match &imp.target {
            ImportTarget::Module(Some(alias)) => {
                if let Some(default_name) = default_module_alias(imp)
                    && alias.value == default_name
                    && ctx.may_fire(&registry::REDUNDANT_IMPORT_ALIAS)
                {
                    let edit_start = imp
                        .file
                        .as_ref()
                        .and_then(|f| f.last())
                        .map(|n| n.span.end)
                        .or_else(|| imp.modules.last().map(|n| n.span.end))
                        .unwrap_or(alias.span.start);
                    let edit_span = Span::new(file_id, edit_start, alias.span.end);
                    let fix = Fix {
                        id: format!("redundant_import_alias:{}:{}", file_id.0, alias.span.start),
                        title: format!("Remove redundant `as {}` alias", alias.value),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: true,
                        edits: vec![TextEdit::new(edit_span, "")],
                        delta: None,
                    };
                    ctx.report(
                        &registry::REDUNDANT_IMPORT_ALIAS,
                        alias.span,
                        format!(
                            "import alias `as {}` matches the default module name",
                            alias.value
                        ),
                    )
                    .with_fix(fix);
                }
            }
            ImportTarget::Items(items) => {
                for (name, alias) in items {
                    if let Some(a) = alias
                        && a.value == name.value
                        && ctx.may_fire(&registry::REDUNDANT_IMPORT_ALIAS)
                    {
                        let edit_span = Span::new(file_id, name.span.end, a.span.end);
                        let fix = Fix {
                            id: format!("redundant_import_alias:{}:{}", file_id.0, a.span.start),
                            title: format!("Remove redundant `as {}` alias", a.value),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: true,
                            edits: vec![TextEdit::new(edit_span, "")],
                            delta: None,
                        };
                        ctx.report(
                            &registry::REDUNDANT_IMPORT_ALIAS,
                            a.span,
                            format!(
                                "import alias `as {}` is identical to the imported name",
                                a.value
                            ),
                        )
                        .with_fix(fix);
                    }
                }
            }
            _ => {}
        }

        // `redundant_prelude_import`: private `use std/<m>` or prelude-reexported item
        // imports are redundant outside `std/core.ril` and `std/prelude.ril`.
        // Short-circuits `unused_import` for flagged items so the same item never emits two diagnostics.
        let mut redundant_prelude_spans: BTreeSet<Span> = BTreeSet::new();
        if vis == Visibility::Private
            && !is_prelude_exempt_stdlib_file_hir(hir, file_id, file_path)
            && let Some(kind) = classify_redundant_prelude_import(imp)
        {
            match kind {
                RedundantPreludeImport::Whole(label) => {
                    if ctx.may_fire(&registry::REDUNDANT_PRELUDE_IMPORT) {
                        let mut report = ctx.report(
                            &registry::REDUNDANT_PRELUDE_IMPORT,
                            spanned.span,
                            format!("`{label}` is already re-exported by `std/prelude`"),
                        );
                        report = report.with_help("remove this redundant `use` statement");
                        if is_standalone_line(src, spanned.span) {
                            let remove_span = line_removal_span(src, spanned.span);
                            let fix = Fix {
                                id: format!(
                                    "redundant_prelude_import:{}:{}",
                                    file_id.0, spanned.span.start
                                ),
                                title: format!("Remove redundant prelude import `{label}`"),
                                safety: FixSafety::Safe,
                                kind: FixKind::Lint,
                                is_preferred: true,
                                is_organize_imports: true,
                                edits: vec![TextEdit::new(remove_span, "")],
                                delta: None,
                            };
                            let _ = report.with_fix(fix);
                        }
                    }
                    continue;
                }
                RedundantPreludeImport::Partial {
                    module,
                    redundant,
                    kept,
                } => {
                    for &(_, sp) in &redundant {
                        redundant_prelude_spans.insert(sp);
                    }
                    if ctx.may_fire(&registry::REDUNDANT_PRELUDE_IMPORT) {
                        let names: Vec<&str> = redundant.iter().map(|(n, _)| n.as_str()).collect();
                        let label = if let [single] = names.as_slice() {
                            format!("std/{module}::{single}")
                        } else {
                            format!("std/{module}::({})", names.join(", "))
                        };
                        let report_span = redundant.first().map_or(spanned.span, |(_, sp)| *sp);
                        let mut report = ctx.report(
                            &registry::REDUNDANT_PRELUDE_IMPORT,
                            report_span,
                            format!("`{label}` is already re-exported by `std/prelude`"),
                        );
                        let replacement = if let [only] = kept.as_slice() {
                            format!("use std/{module}::{only}")
                        } else {
                            format!("use std/{module}::({})", kept.join(", "))
                        };
                        report = report.with_help(format!("simplify to `{replacement}`"));
                        let stmt_src = src.get(spanned.span.start..spanned.span.end).unwrap_or("");
                        if !stmt_src.contains('\n') && !stmt_src.contains("--") {
                            let fix = Fix {
                                id: format!(
                                    "redundant_prelude_import:{}:{}",
                                    file_id.0, spanned.span.start
                                ),
                                title: format!(
                                    "Remove redundant prelude import(s) from `std/{module}`"
                                ),
                                safety: FixSafety::Safe,
                                kind: FixKind::Lint,
                                is_preferred: true,
                                is_organize_imports: true,
                                edits: vec![TextEdit::new(spanned.span, replacement)],
                                delta: None,
                            };
                            let _ = report.with_fix(fix);
                        }
                    }
                }
            }
        }

        // `unused_import`: exempt `pub use` and `pkg use` re-exports!
        if vis != Visibility::Private || !ctx.may_fire(&registry::UNUSED_IMPORT) {
            continue;
        }
        match &imp.target {
            ImportTarget::Module(alias) => {
                let bound_name = alias
                    .as_ref()
                    .map(|a| a.value.clone())
                    .or_else(|| default_module_alias(imp));
                let Some(bound) = bound_name else {
                    continue;
                };
                // Check if any resolution outside this `use` statement references a symbol/module
                // spelled via `bound` (or whose target scope/def came from this module).
                let used = macro_names.contains(bound.as_str())
                    || file_refs.iter().any(|&(ref_span, _res)| {
                        if ref_span.start >= spanned.span.start && ref_span.end <= spanned.span.end
                        {
                            return false;
                        }
                        let tok = src.get(ref_span.start..ref_span.end).unwrap_or("");
                        tok == bound
                            || tok.starts_with(&format!("{bound}::"))
                            || tok.starts_with(&format!("{bound}<"))
                    });
                if !used {
                    let remove_span = line_removal_span(src, spanned.span);
                    let fix = Fix {
                        id: format!("unused_import:{}:{}", file_id.0, spanned.span.start),
                        title: format!("Remove unused import `{bound}`"),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: true,
                        edits: vec![TextEdit::new(remove_span, "")],
                        delta: None,
                    };
                    ctx.report(
                        &registry::UNUSED_IMPORT,
                        spanned.span,
                        format!("imported module `{bound}` is never used"),
                    )
                    .with_fix(fix);
                }
            }
            ImportTarget::Items(items) => {
                let mut all_unused = !items.is_empty();
                let mut unused_names = Vec::new();
                for (name, alias) in items {
                    let bound = alias.as_ref().unwrap_or(name);
                    let is_used = macro_names.contains(bound.value.as_str())
                        || file_refs.iter().any(|&(ref_span, res)| {
                            if ref_span.start >= spanned.span.start
                                && ref_span.end <= spanned.span.end
                            {
                                return false;
                            }
                            let tok = src.get(ref_span.start..ref_span.end).unwrap_or("");
                            if tok == bound.value
                                || tok.starts_with(&format!("{}::", bound.value))
                                || tok.starts_with(&format!("{}<", bound.value))
                            {
                                return true;
                            }
                            if let Some(def_id) = res.definition()
                                && referenced_defs.contains(&def_id)
                                && hir.definition(def_id).name.value == name.value
                                && tok == bound.value
                            {
                                return true;
                            }
                            false
                        });
                    if is_used {
                        all_unused = false;
                    } else {
                        unused_names.push(bound.clone());
                    }
                }
                if all_unused {
                    let remove_span = line_removal_span(src, spanned.span);
                    let fix = Fix {
                        id: format!("unused_import:{}:{}", file_id.0, spanned.span.start),
                        title: "Remove unused `use` statement".to_owned(),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: true,
                        edits: vec![TextEdit::new(remove_span, "")],
                        delta: None,
                    };
                    ctx.report(
                        &registry::UNUSED_IMPORT,
                        spanned.span,
                        "unused `use` import",
                    )
                    .with_fix(fix);
                } else {
                    for bound in unused_names {
                        if redundant_prelude_spans.contains(&bound.span) {
                            continue;
                        }
                        ctx.report(
                            &registry::UNUSED_IMPORT,
                            bound.span,
                            format!("imported item `{}` is never used", bound.value),
                        );
                    }
                }
            }
            ImportTarget::Glob => {}
        }
    }
}

fn walk_stmt(
    ctx: &mut LintContext<'_>,
    env: HirEnv<'_>,
    stmt_id: StmtId,
    is_executable: bool,
    inside_private_sub: bool,
    referenced_defs: &BTreeSet<DefinitionId>,
    outer_live: &mut BTreeMap<String, Span>,
) {
    let HirEnv {
        hir,
        file_id,
        ast,
        src,
        reexported_pub_defs,
        ..
    } = env;
    let spanned = ast.stmt(stmt_id);
    let stmt = &spanned.value;

    // `unreachable_pub`:
    // 1. `pub` / `pkg` declaration at an executable root cannot be imported externally.
    // 2. `pub` item inside a private `sub` that is not re-exported at a public facade.
    let reexported_via_facade = stmt_decl_name_span(stmt)
        .and_then(|sp| find_def_at(hir, sp))
        .is_some_and(|def_id| reexported_pub_defs.contains(&def_id));
    if is_executable
        && !inside_private_sub
        && stmt.visibility != Visibility::Private
        && ctx.may_fire(&registry::UNREACHABLE_PUB)
    {
        let kw = if stmt.visibility == Visibility::Public {
            "pub"
        } else {
            "pkg"
        };
        let prefix = format!("{kw} ");
        if src
            .get(spanned.span.start..spanned.span.start.saturating_add(4))
            .is_some_and(|s| s == prefix)
        {
            let kw_span = Span::new(file_id, spanned.span.start, spanned.span.start + 4);
            let fix = Fix {
                id: format!("unreachable_pub:{}:{}", file_id.0, kw_span.start),
                title: format!("Remove unreachable `{kw}` modifier"),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(kw_span, "")],
                delta: None,
            };
            ctx.report(
                &registry::UNREACHABLE_PUB,
                Span::new(file_id, spanned.span.start, spanned.span.start + 3),
                format!("`{kw}` declaration in an executable root is unreachable externally"),
            )
            .with_fix(fix);
        }
    } else if inside_private_sub
        && stmt.visibility == Visibility::Public
        && !reexported_via_facade
        && ctx.may_fire(&registry::UNREACHABLE_PUB)
        && src
            .get(spanned.span.start..spanned.span.start.saturating_add(4))
            .is_some_and(|s| s == "pub ")
    {
        let pub_span = Span::new(file_id, spanned.span.start, spanned.span.start + 4);
        let fix = Fix {
            id: format!("unreachable_pub:{}:{}", file_id.0, pub_span.start),
            title: "Remove unreachable `pub` modifier".to_owned(),
            safety: FixSafety::Safe,
            kind: FixKind::Lint,
            is_preferred: true,
            is_organize_imports: false,
            edits: vec![TextEdit::new(pub_span, "")],
            delta: None,
        };
        ctx.report(
            &registry::UNREACHABLE_PUB,
            Span::new(file_id, spanned.span.start, spanned.span.start + 3),
            "`pub` declaration inside a private `sub` is unreachable outside this module",
        )
        .with_fix(fix);
    }

    match &stmt.kind {
        StmtKind::Function(fun) => {
            let is_main = is_executable && fun.name.value == "main";
            let is_test = hir.stmt_has_test_attr(file_id, stmt);
            if stmt.visibility == Visibility::Private
                && !is_main
                && !is_test
                && !fun.name.value.starts_with('_')
                && fun.body.is_some()
                && ctx.may_fire(&registry::UNUSED_PRIVATE_ITEM)
                && let Some(def_id) = find_def_at(hir, fun.name.span)
                && !referenced_defs.contains(&def_id)
            {
                ctx.report(
                    &registry::UNUSED_PRIVATE_ITEM,
                    fun.name.span,
                    format!(
                        "private function `{}` is never called or referenced",
                        fun.name.value
                    ),
                );
            }

            // `unused_generic_param` on functions.
            if ctx.may_fire(&registry::UNUSED_GENERIC_PARAM) {
                for g in &fun.generics {
                    if !g.name.value.starts_with('_')
                        && let Some(def_id) = find_def_at(hir, g.name.span)
                        && !referenced_defs.contains(&def_id)
                    {
                        ctx.report(
                            &registry::UNUSED_GENERIC_PARAM,
                            g.name.span,
                            format!("generic parameter `{}` is never used", g.name.value),
                        );
                    }
                }
            }

            // `unused_param` (exempt bodyless primitives, `_`-prefixed, linear/Result params,
            // and functions whose body still contains unexpanded macros due to expansion failure).
            if let Some(body_id) = fun.body {
                let mut fn_env = env;
                if expr_has_unexpanded_macro(ast, body_id) {
                    fn_env.suppress_unused = true;
                }
                let mut fn_live = outer_live.clone();
                for p in &fun.signature.params {
                    if let Some(name) = &p.name {
                        if matches!(p.mode, Mode::Mut | Mode::Shared | Mode::Ref) {
                            fn_live.insert(name.value.clone(), name.span);
                        }
                        if !fn_env.suppress_unused
                            && (p.mode == Mode::Plain || p.mode == Mode::Ref)
                            && !name.value.starts_with('_')
                            && ctx.may_fire(&registry::UNUSED_PARAM)
                            && let Some(def_id) = find_def_at(hir, name.span)
                            && !referenced_defs.contains(&def_id)
                            && !is_must_consume_or_result(ctx, def_id)
                        {
                            let insert = Span::new(file_id, name.span.start, name.span.start);
                            let fix = Fix {
                                id: format!("unused_param:{}:{}", file_id.0, name.span.start),
                                title: format!("Prefix parameter with `_`: `_{}`", name.value),
                                safety: FixSafety::Safe,
                                kind: FixKind::Lint,
                                is_preferred: true,
                                is_organize_imports: false,
                                edits: vec![TextEdit::new(insert, "_")],
                                delta: None,
                            };
                            ctx.report(
                                &registry::UNUSED_PARAM,
                                name.span,
                                format!("parameter `{}` is never used", name.value),
                            )
                            .with_fix(fix);
                        }
                    }
                }
                for &h in &fun.helpers {
                    walk_stmt(ctx, fn_env, h, false, false, referenced_defs, &mut fn_live);
                }
                walk_expr(ctx, fn_env, body_id, referenced_defs, &fn_live);
            }
        }
        StmtKind::Type(decl) => {
            if stmt.visibility == Visibility::Private
                && !decl.name.value.starts_with('_')
                && ctx.may_fire(&registry::UNUSED_PRIVATE_ITEM)
                && let Some(def_id) = find_def_at(hir, decl.name.span)
                && !referenced_defs.contains(&def_id)
                && !any_variant_referenced(hir, def_id, referenced_defs)
            {
                ctx.report(
                    &registry::UNUSED_PRIVATE_ITEM,
                    decl.name.span,
                    format!("private type `{}` is never used", decl.name.value),
                );
            }
            // `unused_generic_param`: transparent `type A<T> = ...` ONLY (NEVER nominal/opaque/sum!).
            if decl.kind == lang_syntax::syntax::TypeKind::Alias
                && matches!(decl.definition, TypeDefinition::Data(_))
                && ctx.may_fire(&registry::UNUSED_GENERIC_PARAM)
            {
                for g in &decl.generics {
                    if !g.name.value.starts_with('_')
                        && let Some(def_id) = find_def_at(hir, g.name.span)
                        && !referenced_defs.contains(&def_id)
                    {
                        ctx.report(
                            &registry::UNUSED_GENERIC_PARAM,
                            g.name.span,
                            format!(
                                "generic parameter `{}` on type alias is never used",
                                g.name.value
                            ),
                        );
                    }
                }
            }
        }
        StmtKind::Effect { name, .. } | StmtKind::EffectAlias { name, .. } => {
            if stmt.visibility == Visibility::Private
                && !name.value.starts_with('_')
                && ctx.may_fire(&registry::UNUSED_PRIVATE_ITEM)
                && let Some(def_id) = find_def_at(hir, name.span)
                && !referenced_defs.contains(&def_id)
            {
                ctx.report(
                    &registry::UNUSED_PRIVATE_ITEM,
                    name.span,
                    format!("private effect `{}` is never used", name.value),
                );
            }
        }
        StmtKind::Sub { name, items, .. } => {
            let sub_is_private = inside_private_sub || stmt.visibility == Visibility::Private;
            check_imports_in_block(ctx, env, items, referenced_defs);
            let mut sub_live = BTreeMap::new();
            for &item in items {
                walk_stmt(
                    ctx,
                    env,
                    item,
                    false,
                    sub_is_private,
                    referenced_defs,
                    &mut sub_live,
                );
            }
            if stmt.visibility == Visibility::Private
                && !name.value.starts_with('_')
                && ctx.may_fire(&registry::UNUSED_PRIVATE_ITEM)
                && let Some(def_id) = find_def_at(hir, name.span)
                && !referenced_defs.contains(&def_id)
                && !sub_used_by_facade_or_import(hir, ast, def_id, &name.value, reexported_pub_defs)
            {
                ctx.report(
                    &registry::UNUSED_PRIVATE_ITEM,
                    name.span,
                    format!("private submodule `{}` is never referenced", name.value),
                );
            }
        }
        StmtKind::Binding(binding) => {
            let lang_syntax::syntax::Binding {
                storage,
                pattern,
                value,
                fallback,
                ..
            } = binding.as_ref();
            if let Some(v) = value {
                walk_expr(ctx, env, *v, referenced_defs, outer_live);
            }
            if let Some(fb) = fallback {
                walk_expr(ctx, env, *fb, referenced_defs, outer_live);
            }
            // Check unused local bindings (plain `let` / `let ref` / `let via`; `var`/`mut`/`^mut` are E0527)
            // and `shadowed_live_binding` when inner block shadows an outer live binding.
            let is_plain_or_ref =
                !storage.variable && matches!(storage.mode, Mode::Plain | Mode::Ref | Mode::Via);
            let is_live = storage.variable
                || matches!(
                    storage.mode,
                    Mode::Mut | Mode::Shared | Mode::Ref | Mode::Via
                );
            check_pattern_binders(
                ctx,
                env,
                *pattern,
                is_plain_or_ref,
                is_live,
                referenced_defs,
                outer_live,
            );
        }
        StmtKind::Defer { body: e, .. } => {
            walk_expr(ctx, env, *e, referenced_defs, outer_live);
        }
        StmtKind::With(handlers) => {
            for h in handlers {
                walk_expr(ctx, env, h.value, referenced_defs, outer_live);
            }
        }
        StmtKind::WithCall { call, .. } => {
            walk_expr(ctx, env, *call, referenced_defs, outer_live);
        }
        StmtKind::Expr(e) => {
            walk_expr(ctx, env, *e, referenced_defs, outer_live);
        }
        StmtKind::ForeignUse { items, .. } => {
            for &item in items {
                walk_stmt(
                    ctx,
                    env,
                    item,
                    is_executable,
                    inside_private_sub,
                    referenced_defs,
                    outer_live,
                );
            }
        }
        StmtKind::ModuleForbids(_) | StmtKind::Import(_) | StmtKind::Macro(_) | StmtKind::Error => {
        }
    }
}

struct UnexpandedMacroFinder {
    found: bool,
}

impl<'a> AstVisitor<'a> for UnexpandedMacroFinder {
    fn visit_expr(&mut self, ast: &'a Ast, id: ExprId) {
        if self.found {
            return;
        }
        if matches!(ast.expr(id).value, Expr::Macro(_)) {
            self.found = true;
            return;
        }
        lang_syntax::visit::walk_expr(self, ast, id);
    }
}

fn expr_has_unexpanded_macro(ast: &Ast, id: ExprId) -> bool {
    let mut finder = UnexpandedMacroFinder { found: false };
    finder.visit_expr(ast, id);
    finder.found
}

fn check_pattern_binders(
    ctx: &mut LintContext<'_>,
    env: HirEnv<'_>,
    pat_id: PatternId,
    check_unused: bool,
    outer_is_live: bool,
    referenced_defs: &BTreeSet<DefinitionId>,
    outer_live: &mut BTreeMap<String, Span>,
) {
    let HirEnv {
        hir, file_id, ast, ..
    } = env;
    match &ast.pattern(pat_id).value {
        Pattern::Binding(st, name) => {
            let live = outer_is_live
                || st.variable
                || matches!(st.mode, Mode::Mut | Mode::Shared | Mode::Ref | Mode::Via);
            if let Some(&prev_span) = outer_live.get(&name.value)
                && prev_span != name.span
                && ctx.may_fire(&registry::SHADOWED_LIVE_BINDING)
            {
                ctx.report(
                    &registry::SHADOWED_LIVE_BINDING,
                    name.span,
                    format!("binding `{}` shadows an outer live binding", name.value),
                )
                .with_label(prev_span, "outer live binding declared here");
            }
            if live {
                outer_live.insert(name.value.clone(), name.span);
            }
            let local_plain_or_ref = check_unused
                && !env.suppress_unused
                && !st.variable
                && matches!(st.mode, Mode::Plain | Mode::Ref | Mode::Via);
            if local_plain_or_ref
                && !name.value.starts_with('_')
                && ctx.may_fire(&registry::UNUSED_BINDING)
                && let Some(def_id) = find_def_at(hir, name.span)
                && hir.definition(def_id).kind == DefinitionKind::Local
                && !referenced_defs.contains(&def_id)
                && !is_must_consume_or_result(ctx, def_id)
            {
                let insert = Span::new(file_id, name.span.start, name.span.start);
                let fix = Fix {
                    id: format!("unused_binding:{}:{}", file_id.0, name.span.start),
                    title: format!("Prefix unused binding with `_`: `_{}`", name.value),
                    safety: FixSafety::Safe,
                    kind: FixKind::Lint,
                    is_preferred: true,
                    is_organize_imports: false,
                    edits: vec![TextEdit::new(insert, "_")],
                    delta: None,
                };
                ctx.report(
                    &registry::UNUSED_BINDING,
                    name.span,
                    format!("binding `{}` is never used", name.value),
                )
                .with_fix(fix);
            }
        }
        Pattern::DynamicConstructor {
            payload: Some(p), ..
        } => {
            check_pattern_binders(
                ctx,
                env,
                *p,
                check_unused,
                outer_is_live,
                referenced_defs,
                outer_live,
            );
        }
        Pattern::Tuple(ps) | Pattern::Wrap(_, ps) => {
            for &p in ps {
                check_pattern_binders(
                    ctx,
                    env,
                    p,
                    check_unused,
                    outer_is_live,
                    referenced_defs,
                    outer_live,
                );
            }
        }
        Pattern::Slice { elements, .. } => {
            for &p in elements {
                check_pattern_binders(
                    ctx,
                    env,
                    p,
                    check_unused,
                    outer_is_live,
                    referenced_defs,
                    outer_live,
                );
            }
        }
        Pattern::Constructor(_, Some(ps)) => {
            for &p in ps {
                check_pattern_binders(
                    ctx,
                    env,
                    p,
                    check_unused,
                    outer_is_live,
                    referenced_defs,
                    outer_live,
                );
            }
        }
        Pattern::Record { fields, .. } => {
            for f in fields {
                if let Some(p) = f.pattern {
                    check_pattern_binders(
                        ctx,
                        env,
                        p,
                        check_unused,
                        outer_is_live,
                        referenced_defs,
                        outer_live,
                    );
                } else {
                    let live = outer_is_live
                        || f.storage.variable
                        || matches!(
                            f.storage.mode,
                            Mode::Mut | Mode::Shared | Mode::Ref | Mode::Via
                        );
                    if let Some(&prev_span) = outer_live.get(&f.name.value)
                        && prev_span != f.name.span
                        && ctx.may_fire(&registry::SHADOWED_LIVE_BINDING)
                    {
                        ctx.report(
                            &registry::SHADOWED_LIVE_BINDING,
                            f.name.span,
                            format!("binding `{}` shadows an outer live binding", f.name.value),
                        )
                        .with_label(prev_span, "outer live binding declared here");
                    }
                    if live {
                        outer_live.insert(f.name.value.clone(), f.name.span);
                    }
                    let local_plain_or_ref = check_unused
                        && !env.suppress_unused
                        && !f.storage.variable
                        && matches!(f.storage.mode, Mode::Plain | Mode::Ref | Mode::Via);
                    if local_plain_or_ref
                        && !f.name.value.starts_with('_')
                        && ctx.may_fire(&registry::UNUSED_BINDING)
                        && let Some(def_id) = find_def_at(hir, f.name.span)
                        && hir.definition(def_id).kind == DefinitionKind::Local
                        && !referenced_defs.contains(&def_id)
                        && !is_must_consume_or_result(ctx, def_id)
                    {
                        ctx.report(
                            &registry::UNUSED_BINDING,
                            f.name.span,
                            format!("binding `{}` is never used", f.name.value),
                        );
                    }
                }
            }
        }
        Pattern::Subset { binding, .. }
        | Pattern::Typed {
            pattern: binding, ..
        } => {
            check_pattern_binders(
                ctx,
                env,
                *binding,
                check_unused,
                outer_is_live,
                referenced_defs,
                outer_live,
            );
        }
        _ => {}
    }
}

fn walk_expr(
    ctx: &mut LintContext<'_>,
    env: HirEnv<'_>,
    expr_id: ExprId,
    referenced_defs: &BTreeSet<DefinitionId>,
    outer_live: &BTreeMap<String, Span>,
) {
    let HirEnv { file_id, ast, .. } = env;
    match &ast.expr(expr_id).value {
        Expr::Block {
            statements,
            helpers,
        } => {
            check_redundant_with_shadow(ctx, file_id, ast, statements);
            let mut local_live = outer_live.clone();
            for &s in statements {
                walk_stmt(ctx, env, s, false, false, referenced_defs, &mut local_live);
            }
            for &h in helpers {
                walk_stmt(ctx, env, h, false, false, referenced_defs, &mut local_live);
            }
        }
        Expr::Derive {
            base, draft, body, ..
        } => {
            walk_expr(ctx, env, *base, referenced_defs, outer_live);
            let mut local_live = outer_live.clone();
            if draft.value != "_" {
                local_live.insert(draft.value.clone(), draft.span);
            }
            walk_expr(ctx, env, *body, referenced_defs, &local_live);
        }
        Expr::If {
            condition, yes, no, ..
        } => {
            let mut yes_live = outer_live.clone();
            for item in &condition.items {
                match item {
                    lang_syntax::syntax::ConditionItem::Expr(c) => {
                        walk_expr(ctx, env, *c, referenced_defs, &yes_live);
                    }
                    lang_syntax::syntax::ConditionItem::Let {
                        mode,
                        pattern,
                        value,
                        ..
                    } => {
                        walk_expr(ctx, env, *value, referenced_defs, &yes_live);
                        let is_live =
                            matches!(mode, Mode::Mut | Mode::Shared | Mode::Ref | Mode::Via);
                        check_pattern_binders(
                            ctx,
                            env,
                            *pattern,
                            !matches!(mode, Mode::Mut | Mode::Shared),
                            is_live,
                            referenced_defs,
                            &mut yes_live,
                        );
                    }
                }
            }
            walk_expr(ctx, env, *yes, referenced_defs, &yes_live);
            if let Some(n) = no {
                walk_expr(ctx, env, *n, referenced_defs, outer_live);
            }
        }
        Expr::Per {
            source,
            mode,
            pattern,
            state,
            spec,
            body,
            exit,
            ..
        } => {
            walk_expr(ctx, env, *source, referenced_defs, outer_live);
            let mut exit_live = outer_live.clone();
            if let Some(st) = state {
                walk_expr(ctx, env, st.value, referenced_defs, outer_live);
                check_pattern_binders(
                    ctx,
                    env,
                    st.pattern,
                    true,
                    false,
                    referenced_defs,
                    &mut exit_live,
                );
            }
            let mut body_live = exit_live.clone();
            let iter_live = matches!(mode, Mode::Ref | Mode::Via);
            check_pattern_binders(
                ctx,
                env,
                *pattern,
                true,
                iter_live,
                referenced_defs,
                &mut body_live,
            );
            for &h in &spec.helpers {
                walk_stmt(ctx, env, h, false, false, referenced_defs, &mut body_live);
            }
            walk_expr(ctx, env, *body, referenced_defs, &body_live);
            if let Some(exit) = exit {
                walk_expr(ctx, env, *exit, referenced_defs, &exit_live);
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
                walk_expr(ctx, env, init.value, referenced_defs, outer_live);
            }
            let mut exit_live = outer_live.clone();
            for init in inits {
                check_pattern_binders(
                    ctx,
                    env,
                    init.pattern,
                    true,
                    false,
                    referenced_defs,
                    &mut exit_live,
                );
            }
            let mut body_live = exit_live.clone();
            for &h in &spec.helpers {
                walk_stmt(ctx, env, h, false, false, referenced_defs, &mut body_live);
            }
            walk_expr(ctx, env, *body, referenced_defs, &body_live);
            if let Some(exit) = exit {
                walk_expr(ctx, env, *exit, referenced_defs, &exit_live);
            }
        }
        Expr::ArrayComp {
            pattern,
            source,
            body,
            ..
        } => {
            walk_expr(ctx, env, *source, referenced_defs, outer_live);
            let mut body_live = outer_live.clone();
            check_pattern_binders(
                ctx,
                env,
                *pattern,
                true,
                false,
                referenced_defs,
                &mut body_live,
            );
            walk_expr(ctx, env, *body, referenced_defs, &body_live);
        }
        Expr::MapComp {
            pattern,
            source,
            key,
            value,
            ..
        } => {
            walk_expr(ctx, env, *source, referenced_defs, outer_live);
            let mut body_live = outer_live.clone();
            check_pattern_binders(
                ctx,
                env,
                *pattern,
                true,
                false,
                referenced_defs,
                &mut body_live,
            );
            walk_expr(ctx, env, *key, referenced_defs, &body_live);
            walk_expr(ctx, env, *value, referenced_defs, &body_live);
        }
        Expr::RecurJump { args } => {
            for arg in args {
                walk_expr(ctx, env, arg.value, referenced_defs, outer_live);
            }
        }
        Expr::Match { value, arms, .. } => {
            fn walk_match_arms(
                ctx: &mut LintContext<'_>,
                env: HirEnv<'_>,
                arms: &[lang_syntax::syntax::MatchArm],
                referenced_defs: &BTreeSet<DefinitionId>,
                outer_live: &BTreeMap<String, Span>,
            ) {
                for arm in arms {
                    match arm {
                        lang_syntax::syntax::MatchArm::Case {
                            pattern,
                            guard,
                            body,
                        } => {
                            let mut arm_live = outer_live.clone();
                            check_pattern_binders(
                                ctx,
                                env,
                                *pattern,
                                true,
                                false,
                                referenced_defs,
                                &mut arm_live,
                            );
                            if let Some(g) = guard {
                                for item in &g.items {
                                    match item {
                                        lang_syntax::syntax::ConditionItem::Expr(c) => {
                                            walk_expr(ctx, env, *c, referenced_defs, &arm_live);
                                        }
                                        lang_syntax::syntax::ConditionItem::Let {
                                            mode,
                                            pattern,
                                            value,
                                            ..
                                        } => {
                                            walk_expr(ctx, env, *value, referenced_defs, &arm_live);
                                            let is_live = matches!(
                                                mode,
                                                Mode::Mut | Mode::Shared | Mode::Ref | Mode::Via
                                            );
                                            check_pattern_binders(
                                                ctx,
                                                env,
                                                *pattern,
                                                !matches!(mode, Mode::Mut | Mode::Shared),
                                                is_live,
                                                referenced_defs,
                                                &mut arm_live,
                                            );
                                        }
                                    }
                                }
                            }
                            walk_expr(ctx, env, *body, referenced_defs, &arm_live);
                        }
                        lang_syntax::syntax::MatchArm::Expansion(
                            lang_syntax::syntax::TemplateExpansion::Each {
                                pattern,
                                source,
                                items: arms,
                                ..
                            },
                        ) => {
                            walk_expr(ctx, env, *source, referenced_defs, outer_live);
                            let mut loop_live = outer_live.clone();
                            check_pattern_binders(
                                ctx,
                                env,
                                *pattern,
                                true,
                                false,
                                referenced_defs,
                                &mut loop_live,
                            );
                            walk_match_arms(ctx, env, arms, referenced_defs, &loop_live);
                        }
                        lang_syntax::syntax::MatchArm::Expansion(
                            lang_syntax::syntax::TemplateExpansion::Select {
                                condition,
                                yes,
                                no,
                                ..
                            },
                        ) => {
                            let mut yes_live = outer_live.clone();
                            for item in &condition.items {
                                match item {
                                    lang_syntax::syntax::ConditionItem::Expr(c) => {
                                        walk_expr(ctx, env, *c, referenced_defs, &yes_live);
                                    }
                                    lang_syntax::syntax::ConditionItem::Let {
                                        mode,
                                        pattern,
                                        value,
                                        ..
                                    } => {
                                        walk_expr(ctx, env, *value, referenced_defs, &yes_live);
                                        let is_live = matches!(
                                            mode,
                                            Mode::Mut | Mode::Shared | Mode::Ref | Mode::Via
                                        );
                                        check_pattern_binders(
                                            ctx,
                                            env,
                                            *pattern,
                                            !matches!(mode, Mode::Mut | Mode::Shared),
                                            is_live,
                                            referenced_defs,
                                            &mut yes_live,
                                        );
                                    }
                                }
                            }
                            walk_match_arms(ctx, env, yes, referenced_defs, &yes_live);
                            walk_match_arms(ctx, env, no, referenced_defs, outer_live);
                        }
                    }
                }
            }
            walk_expr(ctx, env, *value, referenced_defs, outer_live);
            walk_match_arms(ctx, env, arms, referenced_defs, outer_live);
        }
        Expr::GuardMatch { arms, .. } => {
            for arm in arms {
                match arm {
                    lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                        let mut arm_live = outer_live.clone();
                        for item in &condition.items {
                            match item {
                                lang_syntax::syntax::ConditionItem::Expr(c) => {
                                    walk_expr(ctx, env, *c, referenced_defs, &arm_live);
                                }
                                lang_syntax::syntax::ConditionItem::Let {
                                    mode,
                                    pattern,
                                    value,
                                    ..
                                } => {
                                    walk_expr(ctx, env, *value, referenced_defs, &arm_live);
                                    let is_live =
                                        matches!(mode, Mode::Mut | Mode::Shared | Mode::Ref);
                                    check_pattern_binders(
                                        ctx,
                                        env,
                                        *pattern,
                                        !is_live,
                                        is_live,
                                        referenced_defs,
                                        &mut arm_live,
                                    );
                                }
                            }
                        }
                        walk_expr(ctx, env, *body, referenced_defs, &arm_live);
                    }
                    lang_syntax::syntax::GuardArm::Wildcard(body) => {
                        walk_expr(ctx, env, *body, referenced_defs, outer_live);
                    }
                }
            }
        }
        Expr::Closure { params, body, .. } => {
            let mut body_live = outer_live.clone();
            for p in params {
                if let Some(name) = &p.name {
                    if let Some(&prev_span) = outer_live.get(&name.value)
                        && prev_span != name.span
                        && ctx.may_fire(&registry::SHADOWED_LIVE_BINDING)
                    {
                        ctx.report(
                            &registry::SHADOWED_LIVE_BINDING,
                            name.span,
                            format!("parameter `{}` shadows an outer live binding", name.value),
                        )
                        .with_label(prev_span, "outer live binding declared here");
                    }
                    if matches!(p.mode, Mode::Mut | Mode::Shared | Mode::Ref) {
                        body_live.insert(name.value.clone(), name.span);
                    }
                } else if let Some(pat) = p.pattern {
                    check_pattern_binders(
                        ctx,
                        env,
                        pat,
                        false,
                        matches!(p.mode, Mode::Mut | Mode::Shared | Mode::Ref),
                        referenced_defs,
                        &mut body_live,
                    );
                }
            }
            walk_expr(ctx, env, *body, referenced_defs, &body_live);
        }
        Expr::Call { callee, args } => {
            walk_expr(ctx, env, *callee, referenced_defs, outer_live);
            for a in args {
                walk_expr(ctx, env, a.value, referenced_defs, outer_live);
            }
        }
        Expr::Binary { left, right, .. } => {
            walk_expr(ctx, env, *left, referenced_defs, outer_live);
            walk_expr(ctx, env, *right, referenced_defs, outer_live);
        }
        Expr::In { value, target, .. } => {
            walk_expr(ctx, env, *value, referenced_defs, outer_live);
            match target {
                lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                    for &b in start.iter().chain(end) {
                        walk_expr(ctx, env, b, referenced_defs, outer_live);
                    }
                }
                lang_syntax::syntax::InTarget::Expr(t) => {
                    walk_expr(ctx, env, *t, referenced_defs, outer_live);
                }
            }
        }
        Expr::Pipeline { value, target, .. } => {
            walk_expr(ctx, env, *value, referenced_defs, outer_live);
            walk_expr(ctx, env, *target, referenced_defs, outer_live);
        }
        Expr::Unary { value, .. }
        | Expr::Meta(value)
        | Expr::Cast { value, .. }
        | Expr::Member { base: value, .. }
        | Expr::Transfer {
            value: Some(value), ..
        } => {
            walk_expr(ctx, env, *value, referenced_defs, outer_live);
        }
        Expr::TailJump { args, .. } => {
            for arg in args {
                walk_expr(ctx, env, arg.value, referenced_defs, outer_live);
            }
        }
        Expr::Index { base, index, .. } => {
            walk_expr(ctx, env, *base, referenced_defs, outer_live);
            walk_expr(ctx, env, *index, referenced_defs, outer_live);
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            for &e in items {
                walk_expr(ctx, env, e, referenced_defs, outer_live);
            }
        }
        Expr::Map(entries) => {
            for &(k, v) in entries {
                walk_expr(ctx, env, k, referenced_defs, outer_live);
                walk_expr(ctx, env, v, referenced_defs, outer_live);
            }
        }
        Expr::Record { fields, .. } => {
            for f in fields {
                if let Some(v) = f.explicit_value() {
                    walk_expr(ctx, env, v, referenced_defs, outer_live);
                }
            }
        }
        Expr::Wrap { args, .. } => {
            for a in args {
                walk_expr(ctx, env, a.value, referenced_defs, outer_live);
            }
        }
        _ => {}
    }
}

fn check_redundant_with_shadow(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    statements: &[StmtId],
) {
    if !ctx.may_fire(&registry::REDUNDANT_WITH_SHADOW) {
        return;
    }
    for pair in statements.windows(2) {
        let (Some(&first), Some(&second)) = (pair.first(), pair.get(1)) else {
            continue;
        };
        let s1 = ast.stmt(first);
        let s2 = ast.stmt(second);
        if let (StmtKind::With(hs1), StmtKind::With(hs2)) = (&s1.value.kind, &s2.value.kind)
            && let ([h1], [h2]) = (hs1.as_slice(), hs2.as_slice())
        {
            let op1: Vec<&str> = h1
                .operation
                .segments
                .iter()
                .map(|s| s.name.value.as_str())
                .collect();
            let op2: Vec<&str> = h2
                .operation
                .segments
                .iter()
                .map(|s| s.name.value.as_str())
                .collect();
            if op1 == op2 {
                let fix = Fix {
                    id: format!("redundant_with_shadow:{}:{}", file_id.0, s1.span.start),
                    title: "Remove shadowed `with` handler".to_owned(),
                    safety: FixSafety::Unsafe,
                    kind: FixKind::Lint,
                    is_preferred: false,
                    is_organize_imports: false,
                    edits: vec![TextEdit::new(s1.span, "")],
                    delta: None,
                };
                ctx.report(
                    &registry::REDUNDANT_WITH_SHADOW,
                    s1.span,
                    format!(
                        "`with {}` is immediately shadowed by another handler",
                        op1.join("::")
                    ),
                )
                .with_label(s2.span, "shadowed here")
                .with_fix(fix);
            }
        }
    }
}

fn find_def_at(hir: &Program, name_span: Span) -> Option<DefinitionId> {
    hir.def_by_name_span(name_span)
}

fn stmt_decl_name_span(stmt: &lang_syntax::syntax::Stmt) -> Option<Span> {
    match &stmt.kind {
        StmtKind::Function(fun) => Some(fun.name.span),
        StmtKind::Type(decl) => Some(decl.name.span),
        StmtKind::Effect { name, .. }
        | StmtKind::EffectAlias { name, .. }
        | StmtKind::Sub { name, .. }
        | StmtKind::ForeignUse { name, .. } => Some(name.span),
        _ => None,
    }
}

/// Collects every `DefinitionId` defined inside `file_id` that is publicly re-exported
/// in the module root or in any publicly reachable nested `pub sub` scope.
fn collect_reexported_pub_defs(hir: &Program, file_id: FileId) -> BTreeSet<DefinitionId> {
    let mut out = BTreeSet::new();
    let root = hir.module_scope(file_id);
    let mut stack = vec![root];
    let mut visited = BTreeSet::new();
    while let Some(scope) = stack.pop() {
        if !visited.insert(scope) {
            continue;
        }
        for (_, res, vis) in hir.scope_entries(scope) {
            if vis != Visibility::Public {
                continue;
            }
            if let Some(def_id) = res.definition() {
                let def = hir.definition(def_id);
                if def.name.span.file == file_id {
                    if def.scope != scope {
                        out.insert(def_id);
                    }
                    if let DefinitionKind::Namespace(sub_scope) = def.kind {
                        stack.push(sub_scope);
                    }
                }
            }
            if let lang_hir::Resolution::TypeAndModule(_, sub_scope) = res
                && hir.scope_file(sub_scope) == file_id
            {
                stack.push(sub_scope);
            }
        }
    }
    out
}

fn sub_used_by_facade_or_import(
    hir: &Program,
    ast: &Ast,
    sub_def_id: DefinitionId,
    sub_name: &str,
    reexported_pub_defs: &BTreeSet<DefinitionId>,
) -> bool {
    if let DefinitionKind::Namespace(sub_scope) = hir.definition(sub_def_id).kind {
        for (_, res, _) in hir.scope_entries(sub_scope) {
            if let Some(child_id) = res.definition()
                && reexported_pub_defs.contains(&child_id)
            {
                return true;
            }
        }
    }
    fn has_import_in_block(ast: &Ast, stmts: &[StmtId], sub_name: &str) -> bool {
        stmts.iter().any(|&id| match &ast.stmt(id).value.kind {
            StmtKind::Import(imp) if imp.file.is_none() => {
                imp.modules.iter().any(|m| m.value == sub_name)
            }
            StmtKind::Sub { items, .. } => has_import_in_block(ast, items, sub_name),
            _ => false,
        })
    }
    has_import_in_block(ast, &ast.items, sub_name)
}

fn any_variant_referenced(
    hir: &Program,
    sum_id: DefinitionId,
    referenced: &BTreeSet<DefinitionId>,
) -> bool {
    hir.definitions()
        .any(|(id, def)| def.kind == DefinitionKind::Variant(sum_id) && referenced.contains(&id))
}

fn is_must_consume_or_result(ctx: &LintContext<'_>, def_id: DefinitionId) -> bool {
    let Some(typed) = ctx.typed else {
        return false;
    };
    let Some(ty) = typed.bindings.get(&def_id) else {
        return false;
    };
    typed.is_must_consume(ty) || typed.is_must_inspect(ty)
}

fn module_path_key(imp: &Import) -> String {
    let mut key = String::new();
    if let Some(file) = &imp.file {
        for (i, seg) in file.iter().enumerate() {
            if i > 0 {
                key.push('/');
            }
            key.push_str(&seg.value);
        }
    }
    for m in &imp.modules {
        if !key.is_empty() {
            key.push_str("::");
        }
        key.push_str(&m.value);
    }
    key
}

fn default_module_alias(imp: &Import) -> Option<String> {
    if let Some(last) = imp.modules.last() {
        return Some(last.value.clone());
    }
    let file = imp.file.as_ref()?;
    if file.len() == 1 && file.first().is_some_and(|seg| seg.value == "pkg") {
        return None;
    }
    let stem = file.last()?.value.as_str();
    let mut pascal = String::new();
    for part in stem.split('_') {
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            pascal.extend(first.to_uppercase());
            pascal.push_str(chars.as_str());
        }
    }
    (!pascal.is_empty()).then_some(pascal)
}
