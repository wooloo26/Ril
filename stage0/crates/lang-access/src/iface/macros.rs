//! Compile-time declarations share the module transport with ordinary Ril.
//! Macro signatures participate in compatibility checks, never in the
//! callable or runtime behavior tables.

use std::collections::BTreeMap;

use lang_hir::File;
use lang_source::span::Span;
use lang_syntax::{
    lexer::{Kind, Kw},
    macro_syntax::{MacroExpression, MacroPosition},
    syntax::{Expr, ExprId, StmtId, StmtKind, TypeDefinition, Visibility},
};
use lang_ty::TypedProgram;
use sha2::{Digest, Sha256};

use super::Declaration;

/// A function written with a domain body exports a plain function header.
/// Once expansion has replaced the body, its new syntax already has that form.
pub(super) fn function_prefix(file: &File, statement: Span, body: ExprId) -> Option<Span> {
    let Expr::Macro(expression) = &file.ast.expr(body).value else {
        return None;
    };
    let MacroExpression::FunctionBody { path, .. } = expression.as_ref() else {
        return None;
    };
    let tokens = file.tokens();
    let start = tokens.partition_point(|token| token.span.start < statement.start);
    let path_start = tokens.partition_point(|token| token.span.start < path.span.start);
    let prefix = tokens
        .get(start..path_start)?
        .iter()
        .rfind(|token| token.kind == Kind::Keyword(Kw::Macro))?;
    let path_end = tokens.partition_point(|token| token.span.start < path.span.end);
    let mut after = tokens
        .get(path_end..)?
        .iter()
        .filter(|token| token.kind != Kind::Newline);
    let close = after.next()?;
    if close.kind != Kind::RParen {
        return None;
    }
    Some(Span::new(
        file.id,
        prefix.span.start,
        after.next()?.span.start,
    ))
}

// Retained compile-time bodies are evaluated again by the consuming
// package. Replaying the authored invocation preserves binding identities
// and avoids exposing internal instructions in an interface. Declaration
// lists, in contrast, must publish their actual members.
pub(super) fn preserve_static_calls(
    file: &File,
    replacements: &mut Vec<(Span, String)>,
) -> BTreeMap<Span, Span> {
    let mut retained = BTreeMap::new();
    let ranges = file.expansion_ranges();
    if ranges.is_empty() {
        return retained;
    }
    let ast = &file.original().ast;
    let mut positions = ast
        .macro_insertions()
        .iter()
        .map(|site| (ast.expr(site.expression).span, site.position))
        .collect::<BTreeMap<_, _>>();
    // Module invocations are statements, not list insertions. Publish their
    // generated declarations with the visibility checked at the call site.
    let modules = ast.statements().filter_map(|node| match &node.value.kind {
        StmtKind::Sub { items, .. } => Some(items),
        _ => None,
    });
    for &id in ast.items.iter().chain(modules.flatten()) {
        if let StmtKind::Expr(id) = ast.stmt(id).value.kind
            && matches!(ast.expr(id).value, Expr::Macro(_))
        {
            positions.insert(ast.expr(id).span, MacroPosition::Declarations);
        }
    }
    let calls = ast
        .expressions()
        .filter_map(|node| {
            let Expr::Macro(invocation) = &node.value else {
                return None;
            };
            matches!(
                invocation.as_ref(),
                MacroExpression::Call(_) | MacroExpression::Block(_)
            )
            .then_some(node.span)
        })
        .collect::<std::collections::BTreeSet<_>>();
    for (site, expanded) in ranges {
        if !calls.contains(&site) {
            continue;
        }
        if let Some(position) = positions.get(&site)
            && !matches!(position, MacroPosition::MatchArms)
            && !ast.statements().any(|statement| {
                statement.span.start <= site.start
                    && site.end <= statement.span.end
                    && matches!(&statement.value.kind, StmtKind::Type(decl)
                        if matches!(decl.definition, TypeDefinition::Function(..)))
            })
        {
            continue;
        }
        // Redactions, stripped runtime bodies and resource rewrites win.
        if replacements
            .iter()
            .any(|(span, _)| span.start < expanded.end && expanded.start < span.end)
        {
            continue;
        }
        replacements.push((expanded, authored_text(file, site).to_owned()));
        retained.insert(expanded, site);
    }
    retained
}

/// An exported FFI member is replayed as a declaration, without its
/// expansion context. Retain just the resolved module qualifications used
/// by that declaration, even when its creator imported them elsewhere.
pub(super) fn retain_foreign_modules(
    file: &File,
    hir: &lang_hir::Program,
    replacements: &mut Vec<(Span, String)>,
) {
    if file.macro_expansions().is_empty() {
        return;
    }
    let mut aliases = BTreeMap::new();
    let mut imports = BTreeMap::<Span, String>::new();
    let mut next = 0usize;
    for statement in file.ast.statements() {
        let StmtKind::ForeignUse { name, .. } = &statement.value.kind else {
            continue;
        };
        if statement.value.visibility != Visibility::Public {
            continue;
        }
        let Some(namespace) = hir.def_by_name_span(name.span) else {
            continue;
        };
        let owner = hir.definition(namespace).scope;
        let tokens = file.tokens();
        let start = tokens.partition_point(|token| token.span.start < statement.span.start);
        let end = tokens.partition_point(|token| token.span.start < statement.span.end);
        for token in tokens.get(start..end).unwrap_or_default() {
            let Some(target) = hir
                .resolve(token.span)
                .and_then(|resolution| resolution.module())
            else {
                continue;
            };
            if file.authored_source_span(token.span).is_some()
                || replacements
                    .iter()
                    .any(|(span, _)| span.start <= token.span.start && token.span.end <= span.end)
            {
                continue;
            }
            let module = hir.scope_file(target);
            if module == lang_source::span::FileId::BUILTIN
                || hir.module_scope(module) != target
                || module == file.id
            {
                continue;
            }
            let alias = aliases.entry((owner, target)).or_insert_with(|| {
                if let Some(existing) = hir
                    .scope_entries(owner)
                    .into_iter()
                    .filter_map(|(name, resolution, _)| {
                        (resolution.module() == Some(target)).then_some(name)
                    })
                    .min()
                {
                    return existing;
                }
                let alias = loop {
                    next += 1;
                    let candidate = format!("RilInterfaceModule{next}");
                    if !tokens
                        .iter()
                        .any(|token| token.text(file.source()) == candidate)
                    {
                        break candidate;
                    }
                };
                let path = hir
                    .module_key_for(&hir.file(module).path)
                    .to_string_lossy()
                    .replace(std::path::MAIN_SEPARATOR, "/");
                let anchor = Span::new(file.id, statement.span.start, statement.span.start);
                imports
                    .entry(anchor)
                    .or_default()
                    .push_str(&format!("use {path} as {alias}\n"));
                alias
            });
            if token.text(file.source()) != *alias {
                replacements.push((token.span, alias.clone()));
            }
        }
    }
    replacements.extend(imports);
}

pub(super) fn collect(
    program: &TypedProgram,
    declarations: &mut BTreeMap<String, Declaration>,
    evaluation: &mut BTreeMap<String, String>,
) {
    if !program.hir.files().any(|file| {
        file.path.starts_with("pkg")
            && file.original().ast.statements().any(|statement| {
                statement.value.visibility != Visibility::Private
                    && matches!(statement.value.kind, StmtKind::Macro(_))
            })
    }) {
        return;
    }
    let mut macros = BTreeMap::new();
    let mut helpers = BTreeMap::new();
    for file in program
        .hir
        .files()
        .filter(|file| file.path.starts_with("pkg"))
    {
        let module = file.path.display().to_string();
        for &item in &file.ast.items {
            collect_item(program, file, item, &module, &mut macros, &mut helpers);
        }
    }
    // Macro bodies are token groups before binding. Conservatively include
    // the package's static helpers, including non-public ones. A token that
    // looks like a name in the domain language is not a resolved dependency.
    let helpers = serde_json::to_vec(&helpers.into_iter().collect::<Vec<_>>())
        .unwrap_or_else(|error| lang_source::ice!("macro helper serialization failed: {error}"));
    let environment = Sha256::digest(helpers);
    for (key, (declaration, source)) in macros {
        let mut digest = Sha256::new();
        digest.update(environment);
        digest.update(source.as_bytes());
        evaluation.insert(key.clone(), format!("{:x}", digest.finalize()));
        declarations.insert(key, declaration);
    }
}

fn authored_text(file: &File, span: Span) -> &str {
    file.original()
        .source_text()
        .get(span.start..span.end)
        .unwrap_or_else(|| lang_source::ice!("invalid macro source span {span:?}"))
}

fn collect_item(
    program: &TypedProgram,
    file: &File,
    item: StmtId,
    namespace: &str,
    macros: &mut BTreeMap<String, (Declaration, String)>,
    helpers: &mut BTreeMap<(String, usize), String>,
) {
    let statement = file.ast.stmt(item);
    let span = statement.span;
    let authored = file.authored_span(span);
    let source = file.original().source();
    match &statement.value.kind {
        StmtKind::Sub { name, items, .. } => {
            let namespace = format!("{namespace}::{}", name.value);
            for &nested in items {
                collect_item(program, file, nested, &namespace, macros, helpers);
            }
            return;
        }
        StmtKind::Macro(definition) if statement.value.visibility != Visibility::Private => {
            let header = Span::new(file.id, span.start, definition.body.open.span.start);
            let shape = file.token_text(header).collect::<Vec<_>>().join(" ");
            let declaration = Declaration {
                shape,
                generics: super::generics(program, &file.ast, &definition.generics),
                public: statement.value.visibility == Visibility::Public,
                must_consume: false,
                must_consume_params: Vec::new(),
                invariants: Vec::new(),
                type_meta: None,
                span: file.authored_span(definition.name.span),
            };
            let key = format!("macro {namespace}::{}", definition.name.value);
            // Comments, whitespace, and source coordinates are observable.
            macros.insert(key, (declaration, authored_text(file, authored).to_owned()));
        }
        StmtKind::Macro(_) => {}
        StmtKind::Function(function) if function.is_meta => {}
        StmtKind::Binding(binding) if binding.is_meta => {}
        StmtKind::Type(declaration)
            if matches!(declaration.definition, TypeDefinition::Function(..)) => {}
        _ => return,
    }
    let mut digest = Sha256::new();
    if let Some(position) = source.location(authored.start) {
        digest.update((position.line as u64).to_le_bytes());
        digest.update((position.column as u64).to_le_bytes());
    }
    digest.update(authored_text(file, authored).as_bytes());
    helpers.insert(
        (namespace.to_owned(), authored.start),
        format!("{:x}", digest.finalize()),
    );
}

#[cfg(test)]
mod tests {
    use lang_source::span::{FileId, SourceFile};
    use lang_syntax::{
        lexer,
        parser::{self, FileKind},
        syntax::StmtKind,
    };

    #[test]
    fn domain_function_exposes_a_plain_signature() -> Result<(), String> {
        let source = SourceFile::from_bytes(
            FileId(1),
            "pkg/frame.ril".into(),
            b"pub macro(Layout::bits) fn header(byte: U8) -> (0..2, 0..8, 0..16) { byte -> 1 | 3 | 4 }",
        ).map_err(|error| error.to_string())?;
        let tokens = lexer::lex(&source).map_err(|error| error.to_string())?;
        let ast =
            parser::parse(&source, &tokens, FileKind::Module).map_err(|error| error.to_string())?;
        let file = super::File::new(source, FileKind::Module, ast, tokens);
        let statement = file
            .ast
            .stmt(*file.ast.items.first().ok_or("missing declaration")?);
        let StmtKind::Function(function) = &statement.value.kind else {
            return Err("expected function".into());
        };
        let body = function.body.ok_or("missing body")?;
        let prefix = super::function_prefix(&file, statement.span, body).ok_or("missing prefix")?;
        let mut header = file
            .source_text()
            .get(..file.ast.expr(body).span.start)
            .ok_or("invalid function body span")?
            .to_owned();
        header.replace_range(prefix.start..prefix.end, "");
        assert_eq!(
            header.trim(),
            "pub fn header(byte: U8) -> (0..2, 0..8, 0..16)"
        );
        Ok(())
    }
}
