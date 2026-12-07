//! AST + `TokenIndex` + `CommentStore` → Wadler-Lindig `DocId` lowering for `ril fmt`.

mod decls;
mod exprs;
mod patterns;
mod types;

use lang_source::span::{SourceFile, Span};

use crate::{
    fmt::{
        comments::CommentStore,
        doc::{DocArena, DocId},
        tokens::TokenIndex,
    },
    syntax::{
        Ast, ExprId, GenericArg, Literal, LiteralKind, Member, Path, Segment, StmtId, Visibility,
        WhereProof,
    },
};

pub(super) struct Printer<'src, 'a> {
    pub(super) source: &'src SourceFile,
    pub(super) ast: &'a Ast,
    pub(super) tokens: TokenIndex<'src>,
    pub(super) comments: CommentStore<'src>,
    pub(super) arena: DocArena<'src>,
}

impl<'src, 'a> Printer<'src, 'a> {
    pub(super) fn new(
        source: &'src SourceFile,
        ast: &'a Ast,
        tokens: TokenIndex<'src>,
        comments: CommentStore<'src>,
    ) -> Self {
        Self {
            source,
            ast,
            tokens,
            comments,
            arena: DocArena::new(),
        }
    }

    pub(super) fn print_file(&mut self) -> DocId {
        let items = self.ast.items.clone();
        let body = self.print_stmt_list(&items, 0, self.source.text().len(), false);
        let (dangling, had_dangling) = self.comments.emit_dangling(
            &mut self.arena,
            self.source.text().len(),
            !items.is_empty(),
        );
        let doc = if had_dangling {
            self.arena.concat(&[body, dangling])
        } else {
            body
        };
        self.comments.assert_exhausted();
        doc
    }

    fn line_of(&self, byte_offset: usize) -> usize {
        self.source.location(byte_offset).map_or(1, |loc| loc.line)
    }

    fn end_line_of(&self, span: Span) -> usize {
        let pos = span.end.saturating_sub(1).max(span.start);
        self.line_of(pos)
    }

    fn print_stmt_list(
        &mut self,
        stmts: &[StmtId],
        _container_start: usize,
        container_end: usize,
        inside_container: bool,
    ) -> DocId {
        let mut parts = Vec::new();
        let mut prev_end: Option<usize> = None;

        for (idx, &stmt_id) in stmts.iter().enumerate() {
            let span = self.ast.stmt(stmt_id).span;
            let next_limit = stmts
                .get(idx + 1)
                .map_or(container_end, |&next| self.ast.stmt(next).span.start);

            let (leading, had_leading) =
                self.comments
                    .emit_leading(&mut self.arena, span.start, prev_end.is_some());

            if let Some(pe) = prev_end {
                if !had_leading {
                    if self.tokens.has_blank_line_between(pe, span.start) {
                        parts.push(self.arena.blank_line());
                    } else {
                        parts.push(self.arena.hard_line());
                    }
                } else {
                    parts.push(self.arena.hard_line());
                }
            } else if inside_container && had_leading {
                // Inside a block, leading comments start directly at indented level.
            }

            if had_leading {
                parts.push(leading);
            }

            let stmt_doc = self.print_stmt(stmt_id);
            let end_line = self.end_line_of(span);

            // If a single-line statement ends with a `-- lint:` directive and may wrap across
            // multiple lines, hoist the directive immediately above the statement so it never
            // detaches across wrapped lines.
            let wraps =
                self.tokens.has_newline_in_span(span) || span.end.saturating_sub(span.start) > 90;
            if wraps
                && let Some(dir) = self
                    .comments
                    .take_trailing_directive_on_line(end_line, next_limit)
            {
                let dir_doc = self.arena.text(dir.text);
                let hl = self.arena.hard_line();
                parts.push(dir_doc);
                parts.push(hl);
                parts.push(stmt_doc);
            } else {
                parts.push(stmt_doc);
                if let Some(trailing) =
                    self.comments
                        .emit_trailing_on_line(&mut self.arena, end_line, next_limit)
                {
                    parts.push(trailing);
                }
            }
            prev_end = Some(span.end);
        }

        self.arena.concat(&parts)
    }

    fn print_visibility(&mut self, vis: Visibility) -> DocId {
        match vis {
            Visibility::Private => self.arena.empty(),
            Visibility::Package => self.arena.text("pkg "),
            Visibility::Public => self.arena.text("pub "),
        }
    }

    fn print_meta_attrs(&mut self, stmt_start: usize, limit_end: usize, attrs: &[ExprId]) -> DocId {
        let ast = self.ast;
        let groups = self
            .tokens
            .meta_attr_groups(stmt_start, limit_end, attrs, |id| ast.expr(id).span);
        let mut parts = Vec::new();
        for (idx, (g_start, g_end, slice)) in groups.into_iter().enumerate() {
            if idx > 0 {
                parts.push(self.arena.hard_line());
            }
            let (leading, had_leading) =
                self.comments.emit_leading(&mut self.arena, g_start, false);
            if had_leading {
                parts.push(leading);
            }
            let items: Vec<(Span, DocId)> = slice
                .iter()
                .map(|&e| (self.ast.expr(e).span, self.print_expr(e)))
                .collect();
            let list = self.print_delimited_list("meta(", ")", items, g_start, g_end, false);
            parts.push(list);
        }
        self.arena.concat(&parts)
    }

    fn print_delimited_list(
        &mut self,
        open: &'static str,
        close: &'static str,
        items: Vec<(Span, DocId)>,
        open_search_start: usize,
        close_limit: usize,
        pad_flat: bool,
    ) -> DocId {
        let open_tok = match open {
            "meta(" => "(",
            "str[" => "[",
            "!<" => "<",
            "&up(" | "&return(" => "(",
            other => other,
        };
        let has_dangling_inside = self.comments.has_comment_in(open_search_start, close_limit);
        if items.is_empty() {
            if has_dangling_inside {
                let o = self.arena.text(open);
                let hl1 = self.arena.hard_line();
                let (dangling, _) =
                    self.comments
                        .emit_dangling(&mut self.arena, close_limit, false);
                let inner = self.arena.concat(&[hl1, dangling]);
                let indented = self.arena.indent(inner);
                let hl2 = self.arena.hard_line();
                let c = self.arena.text(close);
                return self.arena.concat(&[o, indented, hl2, c]);
            }
            let o = self.arena.text(open);
            let c = self.arena.text(close);
            return self.arena.concat(&[o, c]);
        }

        let force_break =
            self.tokens
                .has_trailing_comma_in(open_search_start, close_limit, open_tok)
                || has_dangling_inside;

        let mut inner = Vec::new();
        let first_pad = if pad_flat {
            self.arena.line()
        } else {
            self.arena.soft_line()
        };
        inner.push(first_pad);

        let len = items.len();
        for (idx, (item_span, item_doc)) in items.into_iter().enumerate() {
            let (leading, had_leading) =
                self.comments
                    .emit_leading(&mut self.arena, item_span.start, idx > 0);
            if had_leading {
                inner.push(leading);
            }
            inner.push(item_doc);
            let is_last = idx + 1 == len;
            let comma = self.arena.text(",");
            if !is_last {
                inner.push(comma);
                inner.push(self.arena.line());
            } else {
                let empty = self.arena.empty();
                let trailing_comma = self.arena.if_break(comma, empty);
                inner.push(trailing_comma);
            }
        }

        let (dangling, had_dangling) =
            self.comments
                .emit_dangling(&mut self.arena, close_limit, true);
        if had_dangling {
            inner.push(dangling);
        }

        let inner_doc = self.arena.concat(&inner);
        let indented = self.arena.indent(inner_doc);
        let close_pad = if pad_flat {
            self.arena.line()
        } else {
            self.arena.soft_line()
        };
        let o = self.arena.text(open);
        let c = self.arena.text(close);
        let body = self.arena.concat(&[o, indented, close_pad, c]);
        self.arena.group_forced(body, force_break || had_dangling)
    }

    fn print_refinement_pred(&mut self, pred: &crate::syntax::RefinementPred) -> DocId {
        match pred {
            crate::syntax::RefinementPred::Named(path) => self.print_path(path),
            crate::syntax::RefinementPred::Expr(expr) => {
                let l = self.arena.text("(");
                let e = self.print_expr(*expr);
                let r = self.arena.text(")");
                self.arena.concat(&[l, e, r])
            }
            crate::syntax::RefinementPred::Lambda { param, body, .. } => {
                let l = self.arena.text("(\\");
                let p = self.arena.owned(param.value.clone());
                let arr = self.arena.text(" -> ");
                let e = self.print_expr(*body);
                let r = self.arena.text(")");
                self.arena.concat(&[l, p, arr, e, r])
            }
            crate::syntax::RefinementPred::Range {
                start,
                end,
                inclusive,
                ..
            } => {
                let mut parts = Vec::new();
                if let Some(s) = start {
                    parts.push(self.print_expr(*s));
                }
                parts.push(self.arena.text(if *inclusive { "..=" } else { ".." }));
                if let Some(e) = end {
                    parts.push(self.print_expr(*e));
                }
                self.arena.concat(&parts)
            }
        }
    }

    fn print_path(&mut self, path: &Path) -> DocId {
        let mut parts = Vec::new();
        for (idx, seg) in path.segments.iter().enumerate() {
            if idx > 0 {
                parts.push(self.arena.text("::"));
            }
            parts.push(self.print_segment(seg, path.span.end));
        }
        self.arena.concat(&parts)
    }

    fn print_segment(&mut self, seg: &Segment, path_end: usize) -> DocId {
        let mut parts = vec![self.arena.owned(seg.name.value.clone())];
        if !seg.arguments.is_empty()
            || self
                .tokens
                .raw_slice(Span::new(seg.name.span.file, seg.name.span.end, path_end))
                .starts_with("<>")
        {
            let items: Vec<(Span, DocId)> = seg
                .arguments
                .iter()
                .map(|arg| {
                    let span = match arg {
                        GenericArg::Type(t) => self.ast.ty(*t).span,
                        GenericArg::Value(e) => self.ast.expr(*e).span,
                        GenericArg::Mode(s) => {
                            s.mode_span.or(s.keyword_span).unwrap_or(seg.name.span)
                        }
                        GenericArg::Effect(_, span) => *span,
                    };
                    (span, self.print_generic_arg(arg))
                })
                .collect();
            parts.push(self.print_delimited_list(
                "<",
                ">",
                items,
                seg.name.span.end,
                path_end,
                false,
            ));
        }
        self.arena.concat(&parts)
    }

    fn wrap_parens(&mut self, doc: DocId, depth: usize) -> DocId {
        let mut cur = doc;
        for _ in 0..depth {
            let l = self.arena.text("(");
            let r = self.arena.text(")");
            cur = self.arena.concat(&[l, cur, r]);
        }
        cur
    }

    fn print_member(&mut self, member: &Member) -> DocId {
        match member {
            Member::Name(n) | Member::Index(n) => self.arena.owned(n.value.clone()),
            Member::Computed(e) => {
                let l = self.arena.text("(");
                let inner = self.print_expr(*e);
                let r = self.arena.text(")");
                self.arena.concat(&[l, inner, r])
            }
        }
    }

    fn print_literal(&mut self, lit: &Literal) -> DocId {
        match lit.kind {
            LiteralKind::String => self.arena.owned(format!("\"{}\"", lit.text)),
            LiteralKind::RawString | LiteralKind::RawBytes => {
                // Use raw_text so multi-line raw strings never get interior indentation added.
                let owned = lit.text.clone();
                // Look up verbatim slice if possible; otherwise owned.
                if owned.contains('\n') {
                    // Doc::Owned handles single-line; for multi-line raw literals we emit via
                    // RawText from source when called from Expr::Literal.
                    self.arena.owned(owned)
                } else {
                    self.arena.owned(owned)
                }
            }
            _ => self.arena.owned(lit.text.clone()),
        }
    }

    /// Formats a sequence of braced items into `inner`, preserving leading comments,
    /// inter-item blank lines, and same-line trailing comments. Returns `prev_end`.
    pub(super) fn print_braced_item_entries<T>(
        &mut self,
        items: &[T],
        end_limit: usize,
        mut span_of: impl FnMut(&Self, &T) -> Span,
        mut render_item: impl FnMut(&mut Self, &T, usize) -> DocId,
        inner: &mut Vec<DocId>,
    ) -> Option<usize> {
        let mut prev_end: Option<usize> = None;
        for (idx, item) in items.iter().enumerate() {
            let item_span = span_of(self, item);
            let next_lim = items
                .get(idx + 1)
                .map_or(end_limit, |next| span_of(self, next).start);
            let (leading, had_leading) =
                self.comments
                    .emit_leading(&mut self.arena, item_span.start, prev_end.is_some());
            if let Some(pe) = prev_end {
                if !had_leading && self.tokens.has_blank_line_between(pe, item_span.start) {
                    inner.push(self.arena.blank_line());
                } else {
                    inner.push(self.arena.hard_line());
                }
            } else {
                inner.push(self.arena.hard_line());
            }
            if had_leading {
                inner.push(leading);
            }
            let doc = render_item(self, item, next_lim);
            inner.push(doc);
            let end_line = self.end_line_of(item_span);
            if let Some(trailing) =
                self.comments
                    .emit_trailing_on_line(&mut self.arena, end_line, next_lim)
            {
                inner.push(trailing);
            }
            prev_end = Some(item_span.end);
        }
        prev_end
    }

    /// Formats a complete ` { ... }` braced item block (or ` {}` when empty and comment-free).
    pub(super) fn print_braced_items<T>(
        &mut self,
        open_search_start: usize,
        close_byte: usize,
        items: &[T],
        span_of: impl FnMut(&Self, &T) -> Span,
        render_item: impl FnMut(&mut Self, &T, usize) -> DocId,
    ) -> DocId {
        if items.is_empty() && !self.comments.has_comment_in(open_search_start, close_byte) {
            return self.arena.text(" {}");
        }
        let mut parts = vec![self.arena.text(" {")];
        let mut inner = Vec::new();
        self.print_braced_item_entries(items, close_byte, span_of, render_item, &mut inner);
        let (dangling, had_d) =
            self.comments
                .emit_dangling(&mut self.arena, close_byte, !items.is_empty());
        if had_d {
            if items.is_empty() {
                inner.push(self.arena.hard_line());
            }
            inner.push(dangling);
        }
        let inner_doc = self.arena.concat(&inner);
        parts.push(self.arena.indent(inner_doc));
        parts.push(self.arena.hard_line());
        parts.push(self.arena.text("}"));
        self.arena.concat(&parts)
    }

    /// Appends a `where` clause containing mixed helper statements and `WhereProof` items,
    /// sorting by source byte offset first so leading, trailing, and dangling comments are
    /// emitted strictly in source order.
    pub(super) fn append_where_clause(
        &mut self,
        parts: &mut Vec<DocId>,
        helpers: &[StmtId],
        proofs: &[WhereProof],
        end_limit: usize,
    ) {
        if helpers.is_empty() && proofs.is_empty() {
            return;
        }
        enum WhereEntry<'p> {
            Stmt(StmtId, Span),
            Proof(&'p WhereProof),
        }
        impl WhereEntry<'_> {
            fn span(&self) -> Span {
                match self {
                    Self::Stmt(_, s) => *s,
                    Self::Proof(wp) => wp.span,
                }
            }
        }
        let mut entries: Vec<WhereEntry<'_>> = Vec::with_capacity(helpers.len() + proofs.len());
        for &h in helpers {
            entries.push(WhereEntry::Stmt(h, self.ast.stmt(h).span));
        }
        for wp in proofs {
            entries.push(WhereEntry::Proof(wp));
        }
        entries.sort_by_key(|e| e.span().start);

        let first_start = entries
            .first()
            .map_or(end_limit, |e| e.span().start)
            .min(end_limit);
        let where_kw_limit = self
            .tokens
            .prev_where_keyword_start(first_start)
            .unwrap_or(first_start);
        let (leading_where, had_lw) =
            self.comments
                .emit_leading(&mut self.arena, where_kw_limit, false);
        parts.push(self.arena.hard_line());
        if had_lw {
            parts.push(leading_where);
        }
        parts.push(self.arena.text("where"));
        let mut body_parts = Vec::new();
        let mut prev_end: Option<usize> = None;
        for (idx, entry) in entries.iter().enumerate() {
            let span = entry.span();
            let next_lim = entries.get(idx + 1).map_or(end_limit, |e| e.span().start);
            let (leading, had_l) =
                self.comments
                    .emit_leading(&mut self.arena, span.start, prev_end.is_some());
            if let Some(pe) = prev_end {
                if !had_l && self.tokens.has_blank_line_between(pe, span.start) {
                    body_parts.push(self.arena.blank_line());
                } else {
                    body_parts.push(self.arena.hard_line());
                }
            }
            if had_l {
                body_parts.push(leading);
            }
            let item_doc = match entry {
                WhereEntry::Stmt(h, _) => self.print_stmt(*h),
                WhereEntry::Proof(wp) => {
                    let pred_doc = self.print_refinement_pred(&wp.pred);
                    if wp.is_exit {
                        let arrow = self.arena.text("-> ");
                        self.arena.concat(&[arrow, pred_doc])
                    } else {
                        pred_doc
                    }
                }
            };
            body_parts.push(item_doc);
            let end_line = self.end_line_of(span);
            if let Some(trailing) =
                self.comments
                    .emit_trailing_on_line(&mut self.arena, end_line, next_lim)
            {
                body_parts.push(trailing);
            }
            prev_end = Some(span.end);
        }
        let (dangling, had_d) = self
            .comments
            .emit_dangling(&mut self.arena, end_limit, false);
        if had_d {
            body_parts.push(self.arena.hard_line());
            body_parts.push(dangling);
        }
        let hl = self.arena.hard_line();
        let items_doc = self.arena.concat(&body_parts);
        let block_where = self.arena.concat(&[hl, items_doc]);
        parts.push(self.arena.indent(block_where));
    }

    /// Appends a block-interior `where` helpers clause (`Block`, `With`, `GuardMatch`)
    /// while preserving comments before `where` and inside the helper list.
    pub(super) fn append_where_helpers(
        &mut self,
        parts: &mut Vec<DocId>,
        helpers: &[StmtId],
        helpers_start: usize,
        container_end: usize,
    ) {
        if helpers.is_empty() {
            return;
        }
        let where_kw_limit = self
            .tokens
            .prev_where_keyword_start(helpers_start)
            .unwrap_or(helpers_start);
        let (leading_w, had_lw) =
            self.comments
                .emit_leading(&mut self.arena, where_kw_limit, false);
        parts.push(self.arena.hard_line());
        if had_lw {
            parts.push(leading_w);
        }
        parts.push(self.arena.text("where"));
        let hl = self.arena.hard_line();
        let h_doc = self.print_stmt_list(helpers, helpers_start, container_end, true);
        parts.push(self.arena.indent_concat(&[hl, h_doc]));
    }
}
