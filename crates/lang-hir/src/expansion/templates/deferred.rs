//! A fold over the representation of a type parameter cannot be run while
//! collecting declarations. Preserve its static input and the callback's
//! lexical bindings until the owner is specialized. Only append-only folds
//! have this representation. An unknown sequence is never an empty sequence.
use super::{Environment, Evaluator, Result, Value, error, evaluate::bind, fragments::Piece};
use lang_source::span::Span;
use lang_syntax::{
    lexer::{IdentKind, Kind, Kw},
    macro_syntax::{MacroPosition, TokenTree},
    syntax::{Ast, ExprId, PatternId},
};
use std::sync::Arc;

impl Evaluator<'_> {
    fn remember(&mut self, pieces: Vec<Piece>) -> usize {
        let index = self.fragments.len();
        self.fragments.push(pieces);
        index
    }

    // A caller's static parameter can still be symbolic at the point
    // where we collect this function. Save a lexical reference, never a
    // spelling that could be looked up in the macro definition's scope.
    pub(super) fn static_parameter(
        &mut self,
        span: Span,
        expected: lang_syntax::syntax::TypeId,
    ) -> Option<Value> {
        let [token] = self.file.tokens_in(span) else {
            return None;
        };
        let supplied = token.text(self.file.source());
        let known = self.file.ast.statements().any(|node| {
            if node.span.start > span.start || node.span.end < span.end {
                return false;
            }
            let lang_syntax::syntax::StmtKind::Function(function) = &node.value.kind else {
                return false;
            };
            function.signature.params.iter().any(|parameter| {
                parameter.is_meta
                    && parameter
                        .name
                        .as_ref()
                        .is_some_and(|name| name.value == supplied)
                    && parameter
                        .ty
                        .is_some_and(|ty| self.compatible_type(ty, expected))
            })
        });
        if !known {
            return None;
        }
        let context = self.file.origin(token.span).context;
        let reference = self.remember(vec![Piece::Source(*token, context)]);
        Some(
            if matches!(
                self.file.ast.ty(expected).value,
                lang_syntax::syntax::Type::Array(..)
            ) {
                Value::DeferredSequence(reference)
            } else {
                Value::Deferred(reference)
            },
        )
    }

    pub(super) fn defer_expression(
        &mut self,
        span: Span,
        environment: &Environment,
        context: usize,
    ) -> Result<usize> {
        // Expression syntax is already balanced by the ordinary parser.
        // Substitute only tokens bound by the template environment.
        let tokens = self
            .file
            .tokens_in(span)
            .iter()
            .copied()
            .map(TokenTree::Token)
            .collect::<Vec<_>>();
        let mut pieces = Vec::new();
        self.render(&tokens, environment, context, &mut pieces)?;
        Ok(self.remember(pieces))
    }

    pub(super) fn reflected_sequence(&mut self, ty: Span, tags: bool, context: usize) -> Value {
        let origin = self.origin(ty, context);
        let token = |kind, spelling: &str| Piece::Inserted(kind, spelling.into(), true, origin);
        let mut pieces = vec![
            Piece::Inserted(Kind::Ident(IdentKind::Pascal), "Meta".into(), false, origin),
            token(Kind::ColonColon, "::"),
            token(
                Kind::Ident(IdentKind::Value),
                if tags { "sum_tags" } else { "sum_cases" },
            ),
            token(Kind::LParen, "("),
            token(Kind::Lt, "<"),
        ];
        pieces.extend(
            self.file
                .tokens_in(ty)
                .iter()
                .map(|&token| Piece::Source(token, context)),
        );
        pieces.extend([token(Kind::Gt, ">"), token(Kind::RParen, ")")]);
        Value::DeferredSequence(self.remember(pieces))
    }

    pub(super) fn deferred_choice(
        &mut self,
        test: usize,
        yes: Value,
        no: Value,
        span: Span,
    ) -> Result<Value> {
        let (Value::Fragment(yes), Value::Fragment(no)) = (yes, no) else {
            return Err(error(span, "a dependent choice requires two templates"));
        };
        let token =
            |kind, spelling: &str| Piece::Inserted(kind, spelling.into(), false, self.generated);
        let pieces = vec![
            token(Kind::Keyword(Kw::Meta), "meta"),
            token(Kind::Keyword(Kw::If), "if"),
            Piece::Nested(test),
            token(Kind::LBrace, "{"),
            Piece::Nested(yes),
            token(Kind::RBrace, "}"),
            token(Kind::Keyword(Kw::Else), "else"),
            token(Kind::LBrace, "{"),
            Piece::Nested(no),
            token(Kind::RBrace, "}"),
        ];
        Ok(Value::Fragment(self.remember(pieces)))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn deferred_fold(
        &mut self,
        tree: &Arc<Ast>,
        source: usize,
        pattern: PatternId,
        state: PatternId,
        initial: Value,
        body: ExprId,
        environment: &Environment,
    ) -> Result<Value> {
        let span = tree.expr(body).span;
        let unsupported = || {
            error(
                span,
                "a dependent template fold must append to the previous sequence",
            )
        };
        let Value::Fragment(empty) = initial else {
            return Err(unsupported());
        };
        if !self
            .fragments
            .get(empty)
            .ok_or_else(unsupported)?
            .iter()
            .all(|piece| matches!(piece, Piece::Source(token, _) if token.kind == Kind::Newline))
        {
            return Err(unsupported());
        }
        let iteration = self.fresh_context(span)?;
        let origin = self.origin(span, iteration);
        let token = |kind, spelling: &str| Piece::Inserted(kind, spelling.into(), false, origin);
        let symbol = format!("macro_element{iteration}");
        let binding = || token(Kind::Ident(IdentKind::Value), &symbol);
        let element = self.remember(vec![binding()]);
        let mut local = environment.clone();
        bind(tree, pattern, Value::Deferred(element), &mut local)?;
        bind(tree, state, initial, &mut local)?;
        let Value::Fragment(fragment) = self.evaluate(tree, body, &local, iteration)? else {
            return Err(unsupported());
        };
        // Erase the empty seed exactly once. Reversing, testing or copying
        // the accumulator would need a different specialization algorithm.
        let mut content = self
            .fragments
            .get(fragment)
            .ok_or_else(unsupported)?
            .iter()
            .filter(|piece| {
                !matches!(piece, Piece::Source(token, _) if token.kind == Kind::Newline)
                    && !matches!(piece, Piece::Inserted(Kind::Newline, ..))
            });
        let (Some(Piece::Nested(previous)), Some(Piece::Nested(current)), None) =
            (content.next(), content.next(), content.next())
        else {
            return Err(unsupported());
        };
        if *previous != empty || *current == empty {
            return Err(unsupported());
        }
        let mut pieces = Vec::new();
        if self.position != Some(MacroPosition::Variants) {
            pieces.push(token(Kind::Keyword(Kw::Meta), "meta"));
        }
        pieces.extend([
            token(Kind::Keyword(Kw::Per), "per"),
            Piece::Nested(source),
            token(Kind::Keyword(Kw::As), "as"),
            binding(),
        ]);
        if self.position == Some(MacroPosition::Variants) {
            pieces.push(token(Kind::Arrow, "->"));
            pieces.push(Piece::Nested(*current));
        } else {
            pieces.extend([
                token(Kind::LBrace, "{"),
                Piece::Nested(*current),
                token(Kind::RBrace, "}"),
            ]);
        }
        Ok(Value::Fragment(self.remember(pieces)))
    }
}
