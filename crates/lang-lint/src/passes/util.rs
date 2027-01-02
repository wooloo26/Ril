use lang_access::Analysis;
use lang_hir::Program;
use lang_source::span::{FileId, Span};
use lang_syntax::{
    lexer::Token,
    syntax::{Ast, Expr, ExprId, StmtId, StmtKind},
    visit::{AstVisitor, walk_expr, walk_stmt},
};
use lang_ty::TypedProgram;

#[derive(Clone, Copy)]
pub(super) struct SyntaxEnv<'a> {
    pub(super) file_id: FileId,
    pub(super) ast: &'a Ast,
    pub(super) tokens: &'a [Token],
    pub(super) src: &'a str,
}

#[derive(Clone, Copy)]
pub(super) struct HirEnv<'a> {
    pub(super) hir: &'a Program,
    pub(super) file_id: FileId,
    pub(super) ast: &'a Ast,
    pub(super) src: &'a str,
    pub(super) file_refs: &'a [(Span, lang_hir::Resolution)],
    pub(super) static_imports: Option<&'a std::collections::BTreeSet<&'a str>>,
    pub(super) file_path: &'a str,
    pub(super) reexported_pub_defs: &'a std::collections::BTreeSet<lang_hir::DefinitionId>,
    pub(super) suppress_unused: bool,
}

#[derive(Clone, Copy)]
pub(super) struct TypedEnv<'a> {
    pub(super) typed: &'a TypedProgram,
    pub(super) file_id: FileId,
    pub(super) ast: &'a Ast,
    pub(super) src: &'a str,
}

#[derive(Clone, Copy)]
pub(super) struct AccessEnv<'a> {
    pub(super) typed: &'a TypedProgram,
    pub(super) analysis: &'a Analysis,
    pub(super) file_id: FileId,
    pub(super) ast: &'a Ast,
    pub(super) src: &'a str,
}

pub(super) fn line_indent_at(src: &str, byte_pos: usize) -> &str {
    let prefix = src.get(..byte_pos).unwrap_or("");
    let line_start = prefix.rfind('\n').map_or(0, |idx| idx + 1);
    let line_prefix = src.get(line_start..byte_pos).unwrap_or("");
    let ws_len = line_prefix
        .bytes()
        .take_while(|&b| b == b' ' || b == b'\t')
        .count();
    line_prefix.get(..ws_len).unwrap_or("")
}

pub(super) fn line_removal_span(src: &str, span: Span) -> Span {
    let mut start = span.start;
    let mut end = span.end;
    let bytes = src.as_bytes();
    while start > 0 && matches!(bytes.get(start - 1), Some(b' ' | b'\t')) {
        start -= 1;
    }
    if bytes.get(end) == Some(&b'\n') {
        end += 1;
    } else if bytes.get(end) == Some(&b'\r') && bytes.get(end + 1) == Some(&b'\n') {
        end += 2;
    }
    Span::new(span.file, start, end)
}

/// Collects every `Expr::RecurJump` targeting the immediately enclosing `loop`
/// (stopping at nested `Loop`/`Per` bodies, `Closure`, `Meta`, `Function`, `Defer`,
/// while still visiting inner `Loop.inits`/`Loop.exit` and `Per.source`/`Per.state`/`Per.exit`).
pub(super) fn collect_direct_recur_jumps(ast: &Ast, expr_id: ExprId, out: &mut Vec<ExprId>) {
    struct Collector<'a> {
        out: &'a mut Vec<ExprId>,
    }

    impl<'ast> AstVisitor<'ast> for Collector<'_> {
        fn visit_ty(&mut self, _ast: &'ast Ast, _id: lang_syntax::syntax::TypeId) {}
        fn visit_pattern(&mut self, _ast: &'ast Ast, _id: lang_syntax::syntax::PatternId) {}

        fn visit_stmt(&mut self, ast: &'ast Ast, id: StmtId) {
            match &ast.stmt(id).value.kind {
                StmtKind::Function(_) | StmtKind::Defer { .. } => {}
                _ => walk_stmt(self, ast, id),
            }
        }

        fn visit_expr(&mut self, ast: &'ast Ast, id: ExprId) {
            match &ast.expr(id).value {
                Expr::RecurJump { .. } => self.out.push(id),
                Expr::Loop { inits, exit, .. } => {
                    for init in inits {
                        self.visit_expr(ast, init.value);
                    }
                    if let Some(exit) = exit {
                        self.visit_expr(ast, *exit);
                    }
                }
                Expr::Per {
                    source,
                    state,
                    exit,
                    ..
                } => {
                    self.visit_expr(ast, *source);
                    if let Some(st) = state {
                        self.visit_expr(ast, st.value);
                    }
                    if let Some(exit) = exit {
                        self.visit_expr(ast, *exit);
                    }
                }
                Expr::Closure { .. } | Expr::Meta(_) => {}
                _ => walk_expr(self, ast, id),
            }
        }
    }

    let mut collector = Collector { out };
    collector.visit_expr(ast, expr_id);
}
