//! A macro block has its own lexical scope. Only host inputs and detached
//! type checks need a copy of a referenced binding in the emitted program.
//! Static arguments and callbacks already carry the evaluation environment.
use super::{File, MacroCall, Origin, Writer};
use lang_source::span::Span;
use lang_syntax::{
    lexer::{Kind, Kw},
    syntax::{Pattern, StmtId, StmtKind},
};
use std::collections::BTreeSet;

pub(super) fn references(file: &File, inputs: impl IntoIterator<Item = Span>) -> BTreeSet<String> {
    use lang_syntax::syntax::Expr;
    let mut names = BTreeSet::new();
    for span in inputs {
        for node in file.ast.expressions() {
            if span.start <= node.span.start
                && node.span.end <= span.end
                && let Expr::Path(path) = &node.value
                && let [name] = path.segments.as_slice()
            {
                names.insert(name.name.value.clone());
            }
        }
    }
    names
}

fn dependencies(
    file: &File,
    locals: &[StmtId],
    inputs: impl IntoIterator<Item = Span>,
) -> Vec<StmtId> {
    if locals.is_empty() {
        return Vec::new();
    }
    let mut names = references(file, inputs);
    let mut required = Vec::new();
    for &id in locals.iter().rev() {
        let StmtKind::Binding(binding) = &file.ast.stmt(id).value.kind else {
            continue;
        };
        let pattern = file.ast.pattern(binding.pattern);
        let matched = match &pattern.value {
            Pattern::Binding(_, name) => names.remove(&name.value),
            _ => file
                .tokens_in(pattern.span)
                .iter()
                .any(|token| names.contains(token.text(file.source()))),
        };
        if matched {
            required.push(id);
            if let Some(expression) = binding.value {
                names.extend(references(file, [file.ast.expr(expression).span]));
            }
        }
    }
    required.reverse();
    required
}

pub(super) fn write_bindings(writer: &mut Writer, file: &File, locals: &[StmtId], origin: Origin) {
    for &local in locals {
        for &token in file.tokens_in(file.ast.stmt(local).span) {
            writer.copy(file, token);
        }
        writer.punctuation(Kind::Semi, origin);
    }
}

pub(super) fn probe_operand(
    writer: &mut Writer,
    file: &File,
    call: &MacroCall,
    span: Span,
    origin: Origin,
) {
    let required = dependencies(file, call.block.as_deref().unwrap_or_default(), [span]);
    if !required.is_empty() {
        writer.punctuation(Kind::LBrace, origin);
        write_bindings(writer, file, &required, origin);
    }
    for &token in file.tokens_in(span) {
        writer.copy(file, token);
    }
    if !required.is_empty() {
        writer.punctuation(Kind::RBrace, origin);
    }
}

impl File {
    /// Ordinary data can be checked independently of the fragment it
    /// feeds. Stop at the first structural or specialization-dependent
    /// binding. Those values stay in their lexical template environment.
    pub fn static_blocks(&self) -> impl Iterator<Item = (Span, &[StmtId])> {
        use lang_syntax::{macro_syntax::MacroExpression, syntax::Expr};
        self.ast.expressions().filter_map(move |node| {
            let Expr::Macro(expression) = &node.value else {
                return None;
            };
            let prefix = expression.block_prefix(&self.ast)?;
            // A domain body is interpreted by its consumer. In particular,
            // layouts lower their bindings together in an ordinary meta block.
            if matches!(expression.as_ref(), MacroExpression::Call(call) if call.body.is_some()) {
                return None;
            }
            let count = prefix
                .iter()
                .take_while(|&&id| self.data_binding(id))
                .count();
            // Check a static selector before choosing a branch. The
            // quoted results remain opaque to the ordinary checker.
            if count == prefix.len()
                && let MacroExpression::Block(block) = expression.as_ref()
                && let Expr::Block { statements, .. } = &self.ast.expr(*block).value
                && let Some(tail) = statements.last()
                && let StmtKind::Expr(id) = self.ast.stmt(*tail).value.kind
                && matches!(
                    self.ast.expr(id).value,
                    Expr::If { .. } | Expr::Match { .. }
                )
            {
                return Some((node.span, statements.as_slice()));
            }
            prefix
                .get(..count)
                .filter(|items| !items.is_empty())
                .map(|locals| (node.span, locals))
        })
    }

    fn data_binding(&self, id: StmtId) -> bool {
        let statement = self.ast.stmt(id);
        let StmtKind::Binding(binding) = &statement.value.kind else {
            return false;
        };
        let Some(value) = binding.value else {
            return false;
        };
        if matches!(
            self.ast.expr(value).value,
            lang_syntax::syntax::Expr::Closure { .. }
        ) {
            return false;
        }
        let tokens = self.tokens_in(statement.span);
        if tokens
            .iter()
            .any(|token| matches!(token.kind, Kind::Keyword(Kw::Quote | Kw::Macro)))
        {
            return false;
        }
        !tokens.windows(3).any(|group| {
            let [module, separator, name] = group else {
                return false;
            };
            separator.kind == Kind::ColonColon
                && matches!(
                    (module.text(self.source()), name.text(self.source())),
                    ("Macro", "identifier" | "fresh") | ("Meta", "sum_tags" | "sum_cases")
                )
        })
    }
}

/// A binding inside a quotation introduces a host local. The initializer
/// can still refer to a static binding with the same spelling.
pub(super) fn shadowed(
    file: &File,
    group: &lang_syntax::macro_syntax::TokenGroup,
) -> BTreeSet<Span> {
    use lang_syntax::{parser, syntax::Expr};
    let mut hidden = BTreeSet::new();
    if !file
        .tokens_in(group.contents_span())
        .iter()
        .any(|token| token.kind == Kind::Keyword(Kw::Let))
    {
        return hidden;
    }
    let Ok(tree) = parser::parse_macro_group(file.source(), group) else {
        return hidden;
    };
    for node in tree.expressions() {
        let Expr::Block { statements, .. } = &node.value else {
            continue;
        };
        for &id in statements {
            let statement = tree.stmt(id);
            let StmtKind::Binding(binding) = &statement.value.kind else {
                continue;
            };
            let Pattern::Binding(_, name) = &tree.pattern(binding.pattern).value else {
                continue;
            };
            hidden.insert(name.span);
            let scope = Span::new(node.span.file, statement.span.end, node.span.end);
            for token in file.tokens_in(scope) {
                if token.kind == Kind::Ident(lang_syntax::lexer::IdentKind::Value)
                    && token.text(file.source()) == name.value
                {
                    hidden.insert(token.span);
                }
            }
        }
    }
    hidden
}
