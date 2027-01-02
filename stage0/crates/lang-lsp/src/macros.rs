//! Macro declarations and call paths in the author's tree. A domain body may
//! contain arbitrary names, so only a parsed call or function prefix is a use.

use std::collections::BTreeMap;

use lang_source::span::{SourceFile, Span};
use lang_syntax::{
    lexer::{self, IdentKind, Kind, Kw},
    macro_syntax::{MacroDefinition, MacroExpression},
    parser,
    syntax::{Ast, Expr, Path, StmtKind, Visibility},
};
use serde_json::{Value, json};

use crate::{analysis::LspState, protocol::extract_doc_comment};

#[derive(Clone, Copy)]
pub(crate) struct Declaration<'a> {
    pub(crate) definition: &'a MacroDefinition,
    pub(crate) span: Span,
}

impl Declaration<'_> {
    pub(crate) fn signature(self, text: &str) -> String {
        lang_driver::doc::macro_signature(text, self.span, self.definition)
    }

    pub(crate) fn documentation(self, text: &str) -> Option<String> {
        extract_doc_comment(text, self.span.start)
    }
}

pub(crate) fn call_path(expression: &Expr) -> Option<&Path> {
    let Expr::Macro(expression) = expression else {
        return None;
    };
    match expression.as_ref() {
        MacroExpression::Call(call) => Some(&call.path),
        MacroExpression::FunctionBody { path, .. } => Some(path),
        MacroExpression::Block(_) | MacroExpression::Template(_) | MacroExpression::Splice(_) => {
            None
        }
    }
}

fn contains(span: Span, offset: usize) -> bool {
    (span.start..=span.end).contains(&offset)
}

// A sub has its own namespace. Only explicit Super segments walk out of it.
// Keep ambiguous or inaccessible names unresolved until HIR supplies a target.
fn visible<'tree, 'path>(
    tree: &'tree Ast,
    offset: usize,
    qualifiers: impl IntoIterator<Item = &'path str>,
) -> BTreeMap<&'tree str, Option<Declaration<'tree>>> {
    let mut ancestors = vec![tree.items.as_slice()];
    let mut scope = tree.items.as_slice();
    while let Some(children) = scope.iter().find_map(|&statement| {
        let node = tree.stmt(statement);
        match &node.value.kind {
            StmtKind::Sub { items, .. } if contains(node.span, offset) => Some(items.as_slice()),
            _ => None,
        }
    }) {
        scope = children;
        ancestors.push(scope);
    }
    let mut parents = ancestors.iter().rev().skip(1);
    let mut descending = false;
    for qualifier in qualifiers {
        if qualifier == "Super" && !descending {
            let Some(parent) = parents.next() else {
                return BTreeMap::new();
            };
            scope = parent;
            continue;
        }
        descending = true;
        let mut matches = scope.iter().filter_map(|&statement| {
            let node = tree.stmt(statement);
            if let StmtKind::Sub { name, items } = &node.value.kind
                && name.value == qualifier
                && (node.value.visibility != Visibility::Private || ancestors.contains(&scope))
            {
                Some(items.as_slice())
            } else {
                None
            }
        });
        let Some(child) = matches.next() else {
            return BTreeMap::new();
        };
        if matches.next().is_some() {
            return BTreeMap::new();
        }
        scope = child;
    }
    let local = ancestors.contains(&scope);
    let mut result = BTreeMap::new();
    for &statement in scope {
        let node = tree.stmt(statement);
        if let StmtKind::Macro(definition) = &node.value.kind
            && (local || node.value.visibility != Visibility::Private)
        {
            result
                .entry(definition.name.value.as_str())
                .and_modify(|slot| *slot = None)
                .or_insert(Some(Declaration {
                    definition,
                    span: node.span,
                }));
        }
    }
    result
}

pub(crate) fn at(tree: &Ast, offset: usize) -> Option<(Declaration<'_>, Span)> {
    for statement in tree.statements() {
        if let StmtKind::Macro(definition) = &statement.value.kind
            && contains(definition.name.span, offset)
        {
            return Some((
                Declaration {
                    definition,
                    span: statement.span,
                },
                definition.name.span,
            ));
        }
    }
    let (last, qualifiers) = tree.expressions().find_map(|expression| {
        let path = call_path(&expression.value)?;
        let (last, qualifiers) = path.segments.split_last()?;
        contains(last.name.span, offset).then_some((last, qualifiers))
    })?;
    let names = visible(
        tree,
        offset,
        qualifiers.iter().map(|segment| segment.name.value.as_str()),
    );
    Some((
        names.get(last.name.value.as_str()).copied().flatten()?,
        last.name.span,
    ))
}

// Avoid reparsing every unrelated newline or pipeline in a file that happens
// to use macros. Only a tail at the top level of a macro block is eligible.
fn in_macro_block<'a>(mut previous: impl Iterator<Item = &'a lexer::Token>) -> bool {
    let mut depth = 0usize;
    while let Some(token) = previous.next() {
        match token.kind {
            Kind::RBrace | Kind::RParen | Kind::RBracket | Kind::InterpolationEnd => depth += 1,
            Kind::LBrace
            | Kind::DotLBrace
            | Kind::LParen
            | Kind::LBracket
            | Kind::InterpolationStart => {
                if depth == 0 {
                    return token.kind == Kind::LBrace
                        && previous
                            .next()
                            .is_some_and(|t| t.kind == Kind::Keyword(Kw::Macro));
                }
                depth -= 1;
            }
            _ => {}
        }
    }
    false
}

fn completion_path(file: &lang_hir::File, offset: usize) -> Option<(Vec<&str>, &str, char)> {
    let source = file.source();
    let end = file
        .tokens()
        .partition_point(|token| token.span.start < offset);
    let mut tokens = file
        .tokens()
        .get(..end)?
        .iter()
        .rev()
        .filter(|token| !matches!(token.kind, Kind::Newline | Kind::Eof))
        .peekable();
    let mut prefix = "";
    let mut start = offset;
    if let Some(token) = tokens.peek()
        && matches!(token.kind, Kind::Ident(_))
        && offset <= token.span.end
    {
        prefix = source.text().get(token.span.start..offset)?;
        start = token.span.start;
        tokens.next();
    }
    let mut qualifiers = Vec::new();
    while tokens
        .peek()
        .is_some_and(|token| token.kind == Kind::ColonColon)
    {
        tokens.next();
        let segment = tokens.next()?;
        if segment.kind != Kind::Ident(IdentKind::Pascal) {
            return None;
        }
        qualifiers.push(segment.text(source));
        start = segment.span.start;
    }
    let previous = tokens.next()?;
    let closing =
        if previous.kind == Kind::LParen && tokens.next()?.kind == Kind::Keyword(Kw::Macro) {
            ')'
        } else if (matches!(previous.kind, Kind::LBrace | Kind::PipeGt | Kind::Semi)
            || source.text().get(previous.span.end..start)?.contains('\n'))
            && in_macro_block(std::iter::once(previous).chain(tokens))
        {
            '}'
        } else {
            return None;
        };
    qualifiers.reverse();
    Some((qualifiers, prefix, closing))
}

pub(crate) fn complete(
    state: &mut LspState,
    uri: &str,
    text: &str,
    offset: usize,
) -> Option<Vec<Value>> {
    if !text.get(..offset)?.contains("macro") {
        return None;
    }
    let (workspace, typed) = state.best_typed(uri)?;
    let file = typed
        .hir
        .files()
        .find(|file| file.path == workspace.entry_logical)?
        .original();
    if file.source_text() != text {
        return None;
    }
    let (qualifiers, prefix, closing) = completion_path(file, offset)?;
    let at_callee = |tree: &Ast| {
        tree.expressions()
            .any(|node| call_path(&node.value).is_some_and(|path| contains(path.span, offset)))
    };
    // An unfinished invocation can leave the module without a completed
    // item list. Close just that path in a parse-only copy of the buffer.
    let repaired;
    let parsed;
    let (tree, text) = if file.ast.items.is_empty() || (closing == '}' && !at_callee(&file.ast)) {
        let mut probe = text.to_owned();
        let mut suffix = String::from("completion()");
        if closing == '}' && file.ast.items.is_empty() {
            // The next brace may belong to the enclosing function. Complete
            // the missing blocks without consuming any surrounding syntax.
            let missing = file
                .tokens()
                .iter()
                .fold(0usize, |depth, token| match token.kind {
                    Kind::LBrace | Kind::DotLBrace => depth + 1,
                    Kind::RBrace => depth.saturating_sub(1),
                    _ => depth,
                });
            suffix.extend(std::iter::repeat_n('}', missing));
        } else if !text.get(offset..)?.trim_start().starts_with(closing) {
            suffix.push(closing);
        }
        probe.insert_str(offset, &suffix);
        repaired = SourceFile::from_bytes(file.id, file.path.clone(), probe.as_bytes()).ok()?;
        let tokens = lexer::lex_with_recovery(&repaired);
        parsed = parser::parse_with_recovery(&repaired, &tokens.tokens, file.kind);
        (&parsed.ast, repaired.text())
    } else {
        (file.ast.as_ref(), text)
    };
    if closing == '}' && !at_callee(tree) {
        return None;
    }
    let mut names = visible(tree, offset, qualifiers.iter().copied());
    let namespace = qualifiers.join("::");
    let imports = typed.hir.macro_definitions(file);
    for (path, &span) in &imports {
        let (parent, name) = path.rsplit_once("::").unwrap_or(("", path));
        if parent != namespace || span.file == file.id {
            continue;
        }
        if let Some(imported) = declaration(&typed.hir, span) {
            names.entry(name).or_insert(Some(imported));
        }
    }
    Some(
        names
            .into_iter()
            .filter_map(|(name, declaration)| {
                let declaration = declaration?;
                let owner = declaration.definition.name.span.file;
                let text = if owner == file.id {
                    text
                } else {
                    typed
                        .hir
                        .files()
                        .find(|other| other.id == owner)?
                        .original()
                        .source_text()
                };
                if !name.starts_with(prefix) {
                    return None;
                }
                let mut item = json!({
                    "label": name,
                    "kind": 3,
                    "detail": declaration.signature(text),
                });
                if let Some(doc) = declaration.documentation(text)
                    && let Some(object) = item.as_object_mut()
                {
                    object.insert(
                        "documentation".into(),
                        json!({ "kind": "markdown", "value": doc }),
                    );
                }
                Some(item)
            })
            .collect(),
    )
}

fn declaration(program: &lang_hir::Program, name: Span) -> Option<Declaration<'_>> {
    let file = program
        .files()
        .find(|file| file.id == name.file)?
        .original();
    file.ast.statements().find_map(|statement| {
        if let StmtKind::Macro(definition) = &statement.value.kind
            && definition.name.span == name
        {
            Some(Declaration {
                definition,
                span: statement.span,
            })
        } else {
            None
        }
    })
}

/// Resolve imports and nested uses by their actual expansion identity. A
/// source-only lookup is retained for incomplete edits and quoted calls.
pub(crate) fn resolved<'a>(
    program: &'a lang_hir::Program,
    file: &'a lang_hir::File,
    offset: usize,
) -> Option<(Declaration<'a>, Span)> {
    let original = file.original();
    if let Some(local) = at(&original.ast, offset) {
        return Some(local);
    }
    for owner in program.files() {
        if let Some(trace) = owner
            .macro_expansions()
            .iter()
            .find(|trace| trace.reference.file == file.id && contains(trace.reference, offset))
        {
            let target = trace
                .definition
                .or_else(|| program.macro_definitions(owner).get(&trace.path).copied())?;
            return Some((declaration(program, target)?, trace.reference));
        }
    }
    if !original
        .ast
        .expressions()
        .any(|node| call_path(&node.value).is_some_and(|path| contains(path.span, offset)))
        && !original.ast.statements().any(|node| {
            matches!(node.value.kind, StmtKind::Import(_) | StmtKind::Macro(_))
                && contains(node.span, offset)
        })
    {
        return None;
    }
    let (target, reference) = authored_uses(program, file)
        .into_iter()
        .find(|(_, span)| contains(*span, offset))?;
    Some((declaration(program, target)?, reference))
}

fn authored_uses(program: &lang_hir::Program, file: &lang_hir::File) -> Vec<(Span, Span)> {
    use lang_syntax::syntax::ImportTarget;
    let file = file.original();
    let names = program.macro_definitions(file);
    let mut result = Vec::new();
    for statement in file.ast.statements() {
        if let StmtKind::Import(import) = &statement.value.kind
            && let ImportTarget::Items(items) = &import.target
        {
            for (name, alias) in items {
                let key = alias.as_ref().unwrap_or(name);
                if let Some(&target) = names.get(&key.value) {
                    result.push((target, name.span));
                    if let Some(alias) = alias {
                        result.push((target, alias.span));
                    }
                }
            }
        }
    }
    // A template may be edited before its first instantiation. Resolve its
    // written invocations without interpreting names inside a DSL body.
    parser::visit_macro_syntax(file.source(), &file.ast, |tree, _| {
        for node in tree.expressions() {
            let Some(path) = call_path(&node.value) else {
                continue;
            };
            let Some((last, qualifiers)) = path.segments.split_last() else {
                continue;
            };
            let reference = last.name.span;
            let local = visible(
                &file.ast,
                reference.start,
                qualifiers.iter().map(|segment| segment.name.value.as_str()),
            );
            if let Some(Some(declaration)) = local.get(last.name.value.as_str()) {
                result.push((declaration.definition.name.span, reference));
            } else {
                let key = path
                    .segments
                    .iter()
                    .map(|segment| segment.name.value.as_str())
                    .collect::<Vec<_>>()
                    .join("::");
                if let Some(&target) = names.get(&key) {
                    result.push((target, reference));
                }
            }
        }
    });
    result
}

pub(crate) fn references(
    program: &lang_hir::Program,
    target: Span,
    include_declaration: bool,
) -> std::collections::BTreeSet<Span> {
    let mut result = std::collections::BTreeSet::new();
    if include_declaration {
        result.insert(target);
    }
    for file in program
        .files()
        .filter(|file| !program.is_embedded_stdlib_file(file.id))
    {
        if file.original().tokens().iter().any(|token| {
            matches!(token.kind, Kind::Keyword(Kw::Macro | Kw::Quote))
                || token.kind == Kind::Keyword(Kw::Use)
        }) {
            for (declaration, reference) in authored_uses(program, file) {
                if declaration == target {
                    result.insert(reference);
                }
            }
        }
        for entry in file.macro_expansions() {
            if entry.definition == Some(target) {
                result.insert(entry.reference);
            }
        }
    }
    result
}

pub(crate) fn hover_trace(file: &lang_hir::File, reference: Span) -> Option<String> {
    let trace = file
        .macro_expansions()
        .iter()
        .find(|trace| trace.reference == reference)?;
    let mut text = String::new();
    let mut order = 0;
    for input in &trace.inputs {
        let name = input.name.as_deref().unwrap_or("input");
        if input.mode == lang_hir::MacroInputMode::Strict {
            order += 1;
            text.push_str(&format!("\n- `{name}` — strict, evaluated #{order}"));
        } else {
            text.push_str(&format!("\n- `{name}` — {}", input.mode.name()));
        }
    }
    let mut parent = trace.parent;
    while let Some(ancestor) = parent.and_then(|index| file.macro_expansions().get(index)) {
        text.push_str(&format!("\n\nExpanded from `{}`", ancestor.path));
        parent = ancestor.parent;
    }
    (!text.is_empty()).then_some(text)
}

pub(crate) fn conflicts(file: &lang_hir::File, reference: Span, name: &str) -> bool {
    visible(&file.original().ast, reference.start, std::iter::empty()).contains_key(name)
}
