//! Instantiate signature types against the lexical chain of macro calls.
//! Tokens are copied for the parser only after the AST has identified the
//! references to replace. Actual types retain the caller's name resolution.
use std::collections::BTreeMap;

use lang_source::span::Span;
use lang_syntax::{
    syntax::{Ast, Path, TypeId},
    visit::{AstVisitor, walk_path},
};

use super::{Evaluator, Result, TypeBinding, TypeBindings, fragments::Piece};

struct References<'a> {
    parameters: &'a TypeBindings,
    replacements: BTreeMap<Span, TypeBinding>,
}

impl<'ast> AstVisitor<'ast> for References<'_> {
    fn visit_path(&mut self, tree: &'ast Ast, path: &'ast Path) {
        if let Some(head) = path.segments.first()
            && let Some(binding) = self.parameters.get(&head.name.value)
        {
            self.replacements.insert(head.name.span, binding.clone());
        }
        walk_path(self, tree, path);
    }
}

impl Evaluator<'_> {
    pub(super) fn signature_type(
        &mut self,
        tree: &Ast,
        ty: TypeId,
        depth: usize,
        pieces: &mut Vec<Piece>,
    ) -> Result<()> {
        let span = tree.ty(ty).span;
        let tokens = self.file.tokens_in(span);
        self.spend(span, tokens.len())?;
        let Some(frame) = depth
            .checked_sub(1)
            .and_then(|index| self.active.get(index))
        else {
            for &token in tokens {
                pieces.push(Piece::Inserted(
                    token.kind,
                    token.text(self.file.source()).to_owned(),
                    token.tight_left,
                    self.file.origin(token.span),
                ));
            }
            return Ok(());
        };
        let context = frame.context;
        let mut references = References {
            parameters: &frame.types,
            replacements: BTreeMap::new(),
        };
        references.visit_ty(tree, ty);
        let replacements = references.replacements;
        for &token in tokens {
            if let Some(binding) = replacements.get(&token.span) {
                // A supplied argument belongs to the enclosing call, not
                // this invocation, even when both parameters share a name.
                let parent = self
                    .active
                    .iter()
                    .take(depth.saturating_sub(1))
                    .rposition(|frame| {
                        frame.span.file == binding.span.file
                            && frame.span.start <= binding.span.start
                            && binding.span.end <= frame.span.end
                    })
                    .map_or(0, |index| index + 1);
                self.signature_type(&binding.tree, binding.ty, parent, pieces)?;
            } else {
                pieces.push(Piece::Source(token, context));
            }
        }
        Ok(())
    }
}
