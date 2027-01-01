//! Temporary, compile-time-only imports for a single expansion session.
//! Copy tokens with their definition origins, never concatenate source text.
//! The imported scopes are discarded before the ordinary HIR is collected.
use super::{Origin, Writer, imports};
use crate::{File, Program};
use lang_source::diag::{Code, Diagnostic};
use lang_syntax::{
    lexer::{IdentKind, Kind, Kw},
    syntax::{Expr, StmtId, StmtKind, Visibility},
};
use std::collections::BTreeMap;

#[derive(Default)]
struct Namespace {
    modules: BTreeMap<String, Namespace>,
    declarations: Vec<imports::ImportedMacro>,
}

impl Namespace {
    fn write(
        &self,
        program: &Program,
        writer: &mut Writer,
        wrapper: Origin,
    ) -> Result<(), Diagnostic> {
        for (name, module) in &self.modules {
            writer.push(Kind::Keyword(Kw::Pub), "pub", false, wrapper);
            writer.push(Kind::Keyword(Kw::Sub), "sub", false, wrapper);
            writer.push(Kind::Ident(IdentKind::Pascal), name, false, wrapper);
            writer.punctuation(Kind::LBrace, wrapper);
            module.write(program, writer, wrapper)?;
            writer.punctuation(Kind::RBrace, wrapper);
            writer.push(Kind::Newline, "\n", false, wrapper);
        }
        for binding in &self.declarations {
            let file = imports::definition_file(program, binding.file).ok_or_else(|| {
                Diagnostic::error(
                    Code::E0204,
                    wrapper.authored,
                    "macro definition file is unavailable",
                )
            })?;
            let statement = file.ast.stmt(binding.declaration);
            let StmtKind::Macro(definition) = &statement.value.kind else {
                return Err(Diagnostic::error(
                    Code::E0204,
                    statement.span,
                    "expected a macro definition",
                ));
            };
            for &token in file.tokens_in(statement.span) {
                let text = if token.span == definition.name.span {
                    &binding.name
                } else {
                    token.text(file.source())
                };
                writer.push(
                    token.kind,
                    text,
                    token.tight_left,
                    Origin {
                        authored: token.span,
                        ..wrapper
                    },
                );
            }
            writer.push(Kind::Newline, "\n", false, wrapper);
        }
        Ok(())
    }
}

pub(super) fn attach(program: &Program, file: &mut File) -> Result<usize, Diagnostic> {
    if !file
        .ast
        .expressions()
        .any(|node| matches!(node.value, Expr::Macro(_)))
    {
        return Ok(0);
    }
    let imports = imports::visible_macros(program, file)?;
    if imports.is_empty() {
        return Ok(0);
    }
    let mut root = Namespace::default();
    for (path, items) in imports {
        let mut scope = &mut root;
        for segment in path.split("::").filter(|segment| !segment.is_empty()) {
            scope = scope.modules.entry(segment.to_string()).or_default();
        }
        scope.declarations.extend(items);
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
    };
    writer.push(Kind::Newline, "\n", false, wrapper);
    root.write(program, &mut writer, wrapper)?;
    writer.copy(file, *end);
    let initial = file.tokens().len();
    writer.finish(file)?;
    Ok(file.tokens().len() - initial)
}

pub(super) fn detach(file: &mut File, extra: usize) -> Result<(), Diagnostic> {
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

pub(super) fn definitions<'a>(
    file: &'a File,
    items: &[StmtId],
    prefix: &str,
    definitions: &mut BTreeMap<String, &'a lang_syntax::macro_syntax::MacroDefinition>,
) -> Result<(), Diagnostic> {
    for &item in items {
        let node = file.ast.stmt(item);
        if let StmtKind::Sub { name, items } = &node.value.kind {
            definitions_for_child(file, items, prefix, &name.value, definitions)?;
            continue;
        }
        let StmtKind::Macro(definition) = &node.value.kind else {
            continue;
        };
        let mut names = std::collections::BTreeSet::new();
        for parameter in &definition.parameters {
            if !names.insert(&parameter.name.value) {
                return Err(Diagnostic::error(
                    Code::E0203,
                    parameter.name.span,
                    "duplicate macro parameter",
                ));
            }
        }
        if !prefix.is_empty() && node.value.visibility == Visibility::Private {
            continue;
        }
        let name = format!("{prefix}{}", definition.name.value);
        if definitions.insert(name, definition).is_some() {
            return Err(Diagnostic::error(
                Code::E0203,
                definition.name.span,
                "duplicate macro definition",
            ));
        }
    }
    Ok(())
}

fn definitions_for_child<'a>(
    file: &'a File,
    items: &[StmtId],
    prefix: &str,
    name: &str,
    definitions: &mut BTreeMap<String, &'a lang_syntax::macro_syntax::MacroDefinition>,
) -> Result<(), Diagnostic> {
    self::definitions(file, items, &format!("{prefix}{name}::"), definitions)
}
