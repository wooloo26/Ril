//! Inline inputs belong to the caller. Count uses along a path, not in the
//! spelling of a template, and keep the inserted block in its control frame.
use super::{Origin, Writer};
use crate::File;
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::{Kind, Kw, Token},
    macro_syntax::{
        InputKind, MacroExpression, MacroParameter, MacroParameterType, TokenGroup, TokenTree,
    },
    parser::{self, FileKind},
    syntax::{Ast, Expr, ExprId, GenericArg, MatchArm, StmtId, StmtKind, Type},
    visit::{self, AstVisitor},
};

pub(super) struct Block {
    name: String,
    ty: Span,
    input: Span,
}

impl Block {
    pub(super) fn bind(
        file: &File,
        parameter: &MacroParameter,
        input: &TokenGroup,
    ) -> Result<Self, Diagnostic> {
        let invalid = || {
            Diagnostic::error(
                Code::E0405,
                input.span(),
                "a trailing Ril block requires a Macro::Block parameter",
            )
        };
        let MacroParameterType::Input(parameter_type) = &parameter.ty else {
            return Err(invalid());
        };
        let Type::Named(path) = &file.ast.ty(parameter_type.ty).value else {
            return Err(invalid());
        };
        let [module, name] = path.segments.as_slice() else {
            return Err(invalid());
        };
        let [GenericArg::Type(result)] = name.arguments.as_slice() else {
            return Err(invalid());
        };
        if parameter_type.kind != InputKind::Value
            || module.name.value != "Macro"
            || !module.arguments.is_empty()
            || name.name.value != "Block"
        {
            return Err(invalid());
        }
        // Check delimiter contents even when the selected template never uses
        // this input. Semantic checks happen in the actual control flow.
        parse_block(file, input)?;
        Ok(Self {
            name: parameter.name.value.clone(),
            ty: file.ast.ty(*result).span,
            input: input.span(),
        })
    }

    pub(super) fn expression(name: &str, ty: Span, input: Span) -> Self {
        Self {
            name: name.into(),
            ty,
            input,
        }
    }

    pub(super) fn name(&self) -> &str {
        &self.name
    }

    pub(super) fn rename(&mut self, index: usize) {
        self.name = format!("macro_inline{index}");
    }

    pub(super) fn insert_all(
        blocks: &[Self],
        writer: &mut Writer,
        file: &File,
        template: &TokenGroup,
        generated: Origin,
    ) -> Result<(), Diagnostic> {
        let tree = parse_block(file, template)?;
        Self::substitute(
            blocks,
            writer,
            file,
            file,
            &tree,
            template.span(),
            generated,
        )
    }

    pub(super) fn insert_rendered(
        blocks: &[Self],
        writer: &mut Writer,
        file: &File,
        mut pending: Writer,
        generated: Origin,
    ) -> Result<(), Diagnostic> {
        pending.push(Kind::Eof, "", false, generated);
        let mut rendered = file.clone();
        rendered.kind = FileKind::Snippet;
        pending.finish(&mut rendered)?;
        let span = rendered.source().span(0, rendered.source_text().len());
        Self::substitute(
            blocks,
            writer,
            file,
            &rendered,
            &rendered.ast,
            span,
            generated,
        )
    }

    fn substitute(
        blocks: &[Self],
        writer: &mut Writer,
        file: &File,
        rendered: &File,
        tree: &Ast,
        template: Span,
        generated: Origin,
    ) -> Result<(), Diagnostic> {
        let mut insertions = Vec::new();
        let mut needs_scope = false;
        let emit = |writer: &mut Writer, span| {
            writer.fragment(
                file,
                span,
                generated.context,
                generated.invocation.unwrap_or(generated.authored),
            );
        };
        let copy = |writer: &mut Writer, span: Span| {
            if std::ptr::eq(rendered, file) {
                emit(writer, span);
            } else {
                for &token in rendered.tokens_in(span) {
                    writer.copy(rendered, token);
                }
            }
        };
        for block in blocks {
            let mut uses = Uses {
                file: rendered,
                name: &block.name,
                positions: Vec::new(),
                count: 0,
                barrier: false,
                error: None,
            };
            uses.visit_ast(tree);
            if let Some(error) = uses.error {
                return Err(error);
            }
            // Even an omitted block must resolve in the caller and satisfy
            // its declared type. The same detached check as a quotation
            // keeps effects, exits and affine obligations out of live code.
            if uses.positions.is_empty() {
                if !needs_scope {
                    writer.punctuation(Kind::LBrace, generated);
                    needs_scope = true;
                }
                writer.punctuation(
                    Kind::Keyword(Kw::Let),
                    Origin {
                        probe: true,
                        ..generated
                    },
                );
                writer.push(
                    Kind::Ident(lang_syntax::lexer::IdentKind::Wildcard),
                    "_",
                    false,
                    generated,
                );
                writer.punctuation(Kind::Colon, generated);
                emit(writer, block.ty);
                writer.punctuation(Kind::Eq, generated);
                writer.punctuation(Kind::LParen, generated);
                for &token in file.tokens_in(block.input) {
                    writer.copy(file, token);
                }
                writer.punctuation(Kind::RParen, generated);
                writer.punctuation(Kind::Semi, generated);
            }
            for position in uses.positions {
                insertions.push((position, block));
            }
        }
        insertions.sort_unstable_by_key(|(position, _)| position.start);
        let mut cursor = template.start;
        for (position, block) in insertions {
            copy(writer, Span::new(file.id, cursor, position.start));
            writer.punctuation(Kind::LBrace, generated);
            writer.punctuation(Kind::Keyword(Kw::Let), generated);
            writer.binding("macro_block_value", generated);
            writer.punctuation(Kind::Colon, generated);
            emit(writer, block.ty);
            writer.punctuation(Kind::Eq, generated);
            writer.punctuation(Kind::LParen, generated);
            for &token in file.tokens_in(block.input) {
                writer.copy(file, token);
            }
            writer.punctuation(Kind::RParen, generated);
            writer.punctuation(Kind::Semi, generated);
            writer.binding("macro_block_value", generated);
            writer.punctuation(Kind::RBrace, generated);
            cursor = position.end;
        }
        copy(writer, Span::new(file.id, cursor, template.end));
        if needs_scope {
            writer.punctuation(Kind::RBrace, generated);
        }
        Ok(())
    }
}

fn parse_block(file: &File, group: &TokenGroup) -> Result<Ast, Diagnostic> {
    let mut tokens = file.tokens_in(group.span()).to_vec();
    let last = group.close.span.end;
    tokens.push(Token {
        kind: Kind::Eof,
        span: Span::new(file.id, last, last),
        tight_left: false,
    });
    parser::parse(file.source(), &tokens, FileKind::Snippet)
}

struct Uses<'a> {
    file: &'a File,
    name: &'a str,
    positions: Vec<Span>,
    count: usize,
    barrier: bool,
    error: Option<Diagnostic>,
}

impl Uses<'_> {
    fn record(&mut self, group: &TokenGroup) {
        let mut content = group
            .content
            .iter()
            .filter(|tree| !matches!(tree,TokenTree::Token(token) if token.kind==Kind::Newline));
        let (Some(TokenTree::Token(token)), None) = (content.next(), content.next()) else {
            return;
        };
        if token.text(self.file.source()) != self.name {
            return;
        }
        let start = self
            .file
            .tokens()
            .partition_point(|item| item.span.start < group.open.span.start);
        let Some(keyword) = start
            .checked_sub(1)
            .and_then(|index| self.file.tokens().get(index))
        else {
            return;
        };
        let span = keyword.span.join(group.span());
        self.count += 1;
        self.positions.push(span);
        if self.barrier {
            self.error = Some(Diagnostic::error(
                Code::E0707,
                span,
                "an inline block cannot cross a loop, closure, handler or cleanup boundary",
            ));
        } else if self.count > 1 {
            self.error = Some(Diagnostic::error(
                Code::E0549,
                span,
                "an inline block can execute at most once on each path",
            ));
        }
    }
}

impl<'ast> AstVisitor<'ast> for Uses<'_> {
    fn visit_stmt_list(&mut self, ast: &'ast Ast, statements: &'ast [StmtId]) {
        let outer = self.barrier;
        for &statement in statements {
            if matches!(
                ast.stmt(statement).value.kind,
                StmtKind::With(_) | StmtKind::WithCall { .. }
            ) {
                self.barrier = true;
            }
            self.visit_stmt(ast, statement);
        }
        self.barrier = outer;
    }

    fn visit_stmt(&mut self, ast: &'ast Ast, statement: StmtId) {
        let outer = self.barrier;
        self.barrier |= matches!(
            ast.stmt(statement).value.kind,
            StmtKind::Function(_) | StmtKind::Defer { .. }
        );
        visit::walk_stmt(self, ast, statement);
        self.barrier = outer;
    }

    fn visit_expr(&mut self, ast: &'ast Ast, id: ExprId) {
        match &ast.expr(id).value {
            Expr::Macro(expression)
                if matches!(expression.as_ref(), MacroExpression::Splice(_)) =>
            {
                if let MacroExpression::Splice(group) = expression.as_ref() {
                    self.record(group);
                }
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                self.visit_condition(ast, condition);
                let before = self.count;
                self.visit_expr(ast, *yes);
                let positive = self.count;
                self.count = before;
                if let Some(no) = no {
                    self.visit_expr(ast, *no);
                }
                self.count = self.count.max(positive);
            }
            Expr::Match { value, arms, .. }
                if arms
                    .iter()
                    .all(|arm| matches!(arm, MatchArm::Case { guard: None, .. })) =>
            {
                self.visit_expr(ast, *value);
                let before = self.count;
                let mut maximum = before;
                for arm in arms {
                    self.count = before;
                    self.visit_match_arm(ast, arm);
                    maximum = maximum.max(self.count);
                }
                self.count = maximum;
            }
            Expr::Closure { .. }
            | Expr::Loop { .. }
            | Expr::Per { .. }
            | Expr::ArrayComp { .. }
            | Expr::MapComp { .. }
            | Expr::MappedRecord { .. }
            | Expr::MappedTuple { .. }
            | Expr::Meta(_) => {
                let outer = self.barrier;
                self.barrier = true;
                visit::walk_expr(self, ast, id);
                self.barrier = outer;
            }
            _ => visit::walk_expr(self, ast, id),
        }
    }
}
