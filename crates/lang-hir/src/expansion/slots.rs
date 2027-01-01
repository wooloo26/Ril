//! Cardinality is a property of the complete tuple, not of one invocation.
//! Calls keep their ordinary single argument unless a tuple member itself
//! is a generator. Neither a function argument nor a pipe creates a slot.
use super::{CallSite, File, Origin, Writer, expand_call};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::Kind,
    macro_syntax::{MacroDefinition, MacroPosition},
    syntax::{Expr, Type},
};
use std::collections::BTreeMap;

#[derive(Default)]
pub(super) struct Tuples {
    parents: BTreeMap<Span, (Span, usize, MacroPosition)>,
    arity: BTreeMap<Span, (usize, Span)>,
}

impl Tuples {
    pub(super) fn collect(file: &File, positions: &mut BTreeMap<Span, MacroPosition>) -> Self {
        let mut tuples = Self::default();
        let tree = &file.ast;
        for pattern in tree.patterns() {
            if let lang_syntax::syntax::Pattern::Macro(expression) = pattern.value {
                positions.insert(tree.expr(expression).span, MacroPosition::Pattern);
            }
        }
        for ty in tree.types_iter() {
            match &ty.value {
                Type::Macro(expression) => {
                    positions.insert(tree.expr(*expression).span, MacroPosition::Type);
                }
                Type::Tuple(elements) => {
                    for (storage, item) in elements {
                        if storage.is_plain()
                            && let Type::Macro(expression) = tree.ty(*item).value
                            && tree.ty(*item).span == tree.expr(expression).span
                        {
                            tuples.parents.insert(
                                tree.expr(expression).span,
                                (ty.span, elements.len(), MacroPosition::TupleTypes),
                            );
                        }
                    }
                }
                _ => {}
            }
        }
        for expr in tree.expressions() {
            if let Expr::Tuple(elements) = &expr.value {
                for &element in elements {
                    if !tree.is_grouped(element)
                        && matches!(tree.expr(element).value, Expr::Macro(_))
                    {
                        tuples.parents.insert(
                            tree.expr(element).span,
                            (expr.span, elements.len(), MacroPosition::TupleValues),
                        );
                    }
                }
            }
        }
        tuples
    }

    pub(super) fn resolve(
        &self,
        file: &File,
        span: Span,
        definition: &MacroDefinition,
        result: Option<MacroPosition>,
    ) -> Option<MacroPosition> {
        let &(_, _, slot) = self.parents.get(&span)?;
        (result == Some(slot) || super::templates::returns_sequence(file, definition))
            .then_some(slot)
    }

    pub(super) fn account(&mut self, span: Span, count: usize) {
        if let Some(&(owner, size, _)) = self.parents.get(&span) {
            let (arity, _) = self.arity.entry(owner).or_insert((size, span));
            *arity = *arity - 1 + count;
        }
    }

    pub(super) fn validate(&self) -> Result<(), Diagnostic> {
        for &(size, span) in self.arity.values() {
            if size == 1 {
                return Err(Diagnostic::error(
                    Code::E0312,
                    span,
                    "a tuple requires zero or at least two elements",
                ));
            }
        }
        Ok(())
    }
}

pub(super) fn expand(
    writer: &mut Writer,
    file: &File,
    site: CallSite<'_>,
    budget: &mut u64,
    context: &mut usize,
    position: MacroPosition,
) -> Result<usize, Diagnostic> {
    let call = site.span;
    let generated = Origin {
        context: *context,
        authored: file.origin(site.definition.body.span()).authored,
        invocation: Some(file.authored_span(call)),
        probe: false,
        strict: false,
        inferred: false,
    };
    let mut pending = Writer::default();
    let closing = match position {
        MacroPosition::RecordFields | MacroPosition::RecordValues => {
            pending.push(Kind::DotLBrace, ".{", false, generated);
            Some(Kind::RBrace)
        }
        MacroPosition::TupleTypes | MacroPosition::TupleValues => {
            pending.punctuation(Kind::LParen, generated);
            Some(Kind::RParen)
        }
        _ => None,
    };
    expand_call(&mut pending, file, site, budget, context)?;
    writer.static_helpers.append(&mut pending.static_helpers);
    if let Some(kind) = closing {
        pending.punctuation(kind, generated);
    }
    pending.push(Kind::Eof, "", false, generated);
    let count = pending
        .write_slot(writer, file, position, generated)
        .map_err(|mut diagnostic| {
            diagnostic.project_spans(|_| call);
            diagnostic
        })?;
    Ok(count)
}
