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
        MacroExpression::Template(_) | MacroExpression::Splice(_) => None,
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

fn completion_path(file: &lang_hir::File, offset: usize) -> Option<(Vec<&str>, &str)> {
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
    if let Some(token) = tokens.peek()
        && matches!(token.kind, Kind::Ident(_))
        && offset <= token.span.end
    {
        prefix = source.text().get(token.span.start..offset)?;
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
    }
    if tokens.next()?.kind != Kind::LParen || tokens.next()?.kind != Kind::Keyword(Kw::Macro) {
        return None;
    }
    qualifiers.reverse();
    Some((qualifiers, prefix))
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
    let (qualifiers, prefix) = completion_path(file, offset)?;
    // An unfinished invocation can leave the module without a completed
    // item list. Close just that path in a parse-only copy of the buffer.
    let repaired;
    let parsed;
    let (tree, text) = if file.ast.items.is_empty() {
        let mut probe = text.to_owned();
        let suffix = if text.get(offset..)?.trim_start().starts_with(')') {
            "completion()"
        } else {
            "completion())"
        };
        probe.insert_str(offset, suffix);
        repaired = SourceFile::from_bytes(file.id, file.path.clone(), probe.as_bytes()).ok()?;
        let tokens = lexer::lex_with_recovery(&repaired);
        parsed = parser::parse_with_recovery(&repaired, &tokens.tokens, file.kind);
        (&parsed.ast, repaired.text())
    } else {
        (file.ast.as_ref(), text)
    };
    let names = visible(tree, offset, qualifiers);
    Some(
        names
            .into_iter()
            .filter_map(|(name, declaration)| {
                let declaration = declaration?;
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
