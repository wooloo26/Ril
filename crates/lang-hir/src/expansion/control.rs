//! A transfer can only reach a target that lexically enclosed it before
//! expansion. This also prevents a generated loop from catching a caller's
//! leave, and a generated closure from catching a caller's return.
use crate::File;
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    syntax::{Ast, Expr, ExprId, StmtId, StmtKind, Transfer},
    visit::{self, AstVisitor},
};

pub(super) fn check(file: &File) -> Result<(), Diagnostic> {
    if file.macro_expansions().is_empty() {
        return Ok(());
    }
    let mut checker = Targets {
        file,
        function: None,
        iteration: None,
        error: None,
    };
    checker.visit_ast(&file.ast);
    checker.error.map_or(Ok(()), Err)
}

struct Targets<'a> {
    file: &'a File,
    function: Option<Span>,
    iteration: Option<Span>,
    error: Option<Diagnostic>,
}

impl Targets<'_> {
    fn transfer(&mut self, span: Span, target: Option<Span>) {
        let Some(target) = target else { return };
        let Some(token) = self.file.tokens_in(span).first() else {
            return;
        };
        let transfer = self.file.origin(token.span);
        let owner_tokens = self.file.tokens_in(target);
        // The target is established by the introducer, not by the expression
        // it happens to end with. An unbraced closure may end in a splice.
        let Some(first) = owner_tokens.first() else {
            return;
        };
        let enclosing = self.file.origin(first.span);
        if transfer.context == enclosing.context {
            return;
        }
        // A caller-authored callback may itself supply template tokens. Its
        // lexical jumps remain valid even if rendering assigned a fresh mark.
        let source = transfer.authored;
        if enclosing.context == 0
            && let Some(last) = owner_tokens
                .last()
                .map(|token| self.file.origin(token.span))
            && last.context == enclosing.context
            && enclosing.authored.file == source.file
            && last.authored.file == source.file
            && enclosing.authored.start <= source.start
            && source.end <= last.authored.end
        {
            return;
        }
        self.error = Some(
            Diagnostic::error(
                Code::E0707,
                token.span,
                "a template cannot capture a control target outside its lexical scope",
            )
            .with_label(target, "this target belongs to a different scope"),
        );
    }
}

impl<'a> AstVisitor<'a> for Targets<'_> {
    fn visit_stmt(&mut self, tree: &'a Ast, id: StmtId) {
        let statement = tree.stmt(id);
        let saved = (self.function, self.iteration);
        if matches!(statement.value.kind, StmtKind::Function(_)) {
            self.function = Some(statement.span);
            self.iteration = None;
        }
        visit::walk_stmt(self, tree, id);
        (self.function, self.iteration) = saved;
    }

    fn visit_expr(&mut self, tree: &'a Ast, id: ExprId) {
        if self.error.is_some() {
            return;
        }
        let node = tree.expr(id);
        let saved = (self.function, self.iteration);
        match &node.value {
            Expr::Closure { .. } | Expr::Meta(_) => {
                self.function = Some(node.span);
                self.iteration = None;
            }
            Expr::Loop { body, .. } | Expr::Per { body, .. } => {
                // Only the loop body owns its transfers. The source, initial
                // state and exit expression still belong to the outer loop.
                let body = tree.expr(*body).span;
                let mut visitor = LoopBody {
                    owner: self,
                    body,
                    target: node.span,
                };
                visit::walk_expr(&mut visitor, tree, id);
                return;
            }
            Expr::Transfer {
                kind: Transfer::Return,
                ..
            }
            | Expr::TailJump { .. } => self.transfer(node.span, self.function),
            Expr::Transfer { .. } | Expr::RecurJump { .. } => {
                self.transfer(node.span, self.iteration);
            }
            Expr::Unary { op, .. } if op.value == "^" => self.transfer(op.span, self.function),
            Expr::Pipeline {
                propagate: Some(operator),
                ..
            } => self.transfer(*operator, self.function),
            _ => {}
        }
        visit::walk_expr(self, tree, id);
        (self.function, self.iteration) = saved;
    }
}

struct LoopBody<'a, 'b> {
    owner: &'a mut Targets<'b>,
    body: Span,
    target: Span,
}

impl<'a> AstVisitor<'a> for LoopBody<'_, '_> {
    fn visit_expr(&mut self, tree: &'a Ast, id: ExprId) {
        let previous = self.owner.iteration;
        if tree.expr(id).span == self.body {
            self.owner.iteration = Some(self.target);
        }
        self.owner.visit_expr(tree, id);
        self.owner.iteration = previous;
    }
}
