//! Temporary, compile-time-only imports for a single expansion session.
//! Copy tokens with their definition origins, never concatenate source text.
//! Public aliases and private helpers resolve through lexical source scopes.
//! The imported declarations are discarded before ordinary HIR collection.
use super::{Origin, Writer, imports};
use crate::{File, Program};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::Kind,
    macro_syntax::MacroDefinition,
    syntax::{Expr, Path, StmtId, StmtKind},
};
use std::{collections::BTreeSet, sync::Arc};

fn validate(file: &File, items: &[StmtId]) -> Result<(), Diagnostic> {
    let mut declarations = BTreeSet::new();
    for &item in items {
        let node = file.ast.stmt(item);
        if let StmtKind::Sub { items, .. } = &node.value.kind {
            validate(file, items)?;
            continue;
        }
        let StmtKind::Macro(definition) = &node.value.kind else {
            continue;
        };
        if !declarations.insert(&definition.name.value) {
            return Err(Diagnostic::error(
                Code::E0203,
                definition.name.span,
                "duplicate macro definition",
            ));
        }
        let mut parameters = BTreeSet::new();
        for parameter in &definition.parameters {
            if !parameters.insert(&parameter.name.value) {
                return Err(Diagnostic::error(
                    Code::E0203,
                    parameter.name.span,
                    "duplicate macro parameter",
                ));
            }
        }
    }
    Ok(())
}

pub(super) fn attach(program: &Program, file: &mut File) -> Result<usize, Diagnostic> {
    validate(file, &file.ast.items)?;
    if !file
        .ast
        .expressions()
        .any(|node| matches!(node.value, Expr::Macro(_)))
    {
        return Ok(0);
    }
    let (scopes, copies) = imports::MacroScopes::collect(program, file)?;
    if copies.is_empty() {
        file.macro_scopes = Arc::new(scopes);
        return Ok(0);
    }
    let mut writer = Writer::default();
    let Some((end, tokens)) = file.tokens().split_last() else {
        return Ok(0);
    };
    for &token in tokens {
        writer.copy(file, token);
    }
    let wrapper = Origin {
        context: usize::MAX,
        authored: end.span,
        invocation: None,
        probe: false,
        strict: false,
        inferred: false,
    };
    for (owner, declaration) in copies {
        let source = imports::definition_file(program, owner).ok_or_else(|| {
            Diagnostic::error(
                Code::E0204,
                end.span,
                "macro definition file is unavailable",
            )
        })?;
        writer.push(Kind::Newline, "\n", false, wrapper);
        for &token in source.tokens_in(source.ast.stmt(declaration).span) {
            writer.copy_fragment_binding(source, token);
            writer.push(
                token.kind,
                token.text(source.source()),
                token.tight_left,
                Origin {
                    authored: token.span,
                    ..wrapper
                },
            );
        }
    }
    writer.copy(file, *end);
    let initial = file.tokens().len();
    writer.finish(file)?;
    file.macro_scopes = Arc::new(scopes);
    Ok(file.tokens().len() - initial)
}

pub(super) fn detach(file: &mut File, extra: usize) -> Result<(), Diagnostic> {
    file.macro_scopes = Arc::default();
    if extra == 0 {
        return Ok(());
    }
    let mut writer = Writer::default();
    if let Some((end, tokens)) = file.tokens().split_last() {
        for &token in tokens.iter().take(tokens.len() - extra) {
            writer.copy(file, token);
        }
        writer.copy(file, *end);
    }
    writer.finish(file)
}

pub(super) fn resolve<'a>(
    file: &'a File,
    path: &Path,
    source: Span,
) -> Result<&'a MacroDefinition, Diagnostic> {
    let target = file.macro_scopes.resolve(source, path)?;
    file.ast
        .statements()
        .find_map(|node| {
            if let StmtKind::Macro(definition) = &node.value.kind
                && file.origin(definition.name.span).authored == target
            {
                Some(definition.as_ref())
            } else {
                None
            }
        })
        .ok_or_else(|| Diagnostic::error(Code::E0204, path.span, "macro definition is unavailable"))
}

/// Select the innermost authored scope. A dependency's spelling must never
/// select a same-named declaration from the caller's file.
pub(super) fn lexical_items(file: &File, site: Span) -> Option<&[StmtId]> {
    if file.id != site.file {
        return None;
    }
    let ast = &file.original().ast;
    let mut items = ast.items.as_slice();
    while let Some(children) = items.iter().find_map(|&id| {
        let stmt = ast.stmt(id);
        if let StmtKind::Sub { items, .. } = &stmt.value.kind
            && stmt.span.start <= site.start
            && site.end <= stmt.span.end
        {
            Some(items.as_slice())
        } else {
            None
        }
    }) {
        items = children;
    }
    Some(items)
}
