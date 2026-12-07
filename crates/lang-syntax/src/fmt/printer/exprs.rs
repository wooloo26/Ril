use lang_source::span::Span;

use crate::{
    fmt::doc::DocId,
    syntax::{
        Argument, Condition, Expr, ExprId, GuardArm, Handler, LiteralKind, MatchArm, Mode,
        Obligations, Parameter, StmtId, StmtKind, StringPart, Transfer, ValueField,
    },
};

use super::Printer;

impl<'src, 'a> Printer<'src, 'a> {
    pub(super) fn print_expr(&mut self, id: ExprId) -> DocId {
        let spanned = self.ast.expr(id);
        let span = spanned.span;
        let expr = spanned.value.clone();
        let self_is_parens = matches!(expr, Expr::Unit | Expr::Tuple(_) | Expr::MappedTuple { .. });
        let pdepth = self.tokens.paren_depth(span, self_is_parens);

        let doc = match expr {
            Expr::Path(path) => self.print_path(&path),
            Expr::Unit => self.arena.text("()"),
            Expr::Literal(lit) => {
                if matches!(lit.kind, LiteralKind::RawString | LiteralKind::RawBytes) {
                    let raw = self.tokens.raw_slice(span);
                    if !raw.is_empty() {
                        self.arena.raw_text(raw)
                    } else {
                        self.print_literal(&lit)
                    }
                } else {
                    self.print_literal(&lit)
                }
            }
            Expr::Interpolated(parts) => {
                let mut out = vec![self.arena.text("\"")];
                for part in parts {
                    match part {
                        StringPart::Text(s) => out.push(self.arena.owned(s)),
                        StringPart::Interpolation(e) => {
                            out.push(self.arena.text("{"));
                            let inner = self.print_expr(e);
                            out.push(self.arena.force_flat(inner));
                            out.push(self.arena.text("}"));
                        }
                    }
                }
                out.push(self.arena.text("\""));
                self.arena.concat(&out)
            }
            Expr::Block { .. } => self.print_block(id, false),
            Expr::With {
                handlers,
                statements,
                helpers,
            } => self.print_with_expr(&handlers, &statements, &helpers, span),
            Expr::Unary { op, value } => {
                if op.value == "?" {
                    let v = self.print_expr(value);
                    let q = self.arena.text("?");
                    self.arena.concat(&[v, q])
                } else if matches!(op.value.as_str(), "ref" | "^mut") {
                    let o = self.arena.owned(op.value);
                    let sp = self.arena.text(" ");
                    let v = self.print_expr(value);
                    self.arena.concat(&[o, sp, v])
                } else {
                    let o = self.arena.owned(op.value);
                    let v = self.print_expr(value);
                    self.arena.concat(&[o, v])
                }
            }
            Expr::Binary { op, left, right } => self.print_binary(op, left, right),
            Expr::Cast { value, target } => {
                let v = self.print_expr(value);
                let l = self.arena.line();
                let kw = self.arena.text("as ");
                let t = self.print_type(target);
                let tail = self.arena.indent_concat(&[l, kw, t]);
                self.arena.group_concat(&[v, tail])
            }
            Expr::Pipeline { .. } => self.print_pipeline_chain(id),
            Expr::Member { base, member, safe } => {
                let b = self.print_expr(base);
                let op = if safe { "?." } else { "." };
                let o = self.arena.text(op);
                let m = self.print_member(&member);
                self.arena.concat(&[b, o, m])
            }
            Expr::Raw(base) => {
                let b = self.print_expr(base);
                let suffix = self.arena.text("::_");
                self.arena.concat(&[b, suffix])
            }
            Expr::Index { base, index, safe } => {
                let b = self.print_expr(base);
                let o = if safe { "?[" } else { "[" };
                let l = self.arena.text(o);
                let i = self.print_expr(index);
                let r = self.arena.text("]");
                self.arena.concat(&[b, l, i, r])
            }
            Expr::Range {
                start,
                end,
                inclusive,
            } => {
                let mut parts = Vec::new();
                if let Some(s) = start {
                    parts.push(self.print_expr(s));
                }
                parts.push(self.arena.text(if inclusive { "..=" } else { ".." }));
                if let Some(e) = end {
                    parts.push(self.print_expr(e));
                }
                self.arena.concat(&parts)
            }
            Expr::In {
                value,
                target,
                pipe_span,
            } => {
                if pipe_span.is_some() {
                    self.print_pipeline_chain(id)
                } else {
                    let prefix = self.arena.text("in");
                    let target_span = match &target {
                        crate::syntax::InTarget::Range { span, .. } => *span,
                        crate::syntax::InTarget::Expr(e) => self.ast.expr(*e).span,
                    };
                    let val_doc = self.print_expr(value);
                    let target_doc = self.print_in_target(&target);
                    let list = self.print_delimited_list(
                        "(",
                        ")",
                        vec![
                            (self.ast.expr(value).span, val_doc),
                            (target_span, target_doc),
                        ],
                        span.start + 2,
                        span.end,
                        false,
                    );
                    self.arena.concat(&[prefix, list])
                }
            }
            Expr::Call { callee, args } => self.print_call(callee, &args, span),
            Expr::Wrap { path, args } => {
                let p = self.print_path(&path);
                let col = self.arena.text("::");
                let items: Vec<(Span, DocId)> = args
                    .iter()
                    .map(|a| (self.ast.expr(a.value).span, self.print_argument(a)))
                    .collect();
                let list =
                    self.print_delimited_list("(", ")", items, path.span.end, span.end, false);
                self.arena.concat(&[p, col, list])
            }
            Expr::DynamicMember { path, member, args } => {
                let p = self.print_path(&path);
                let lb = self.arena.text("::[");
                let m = self.print_expr(member);
                let rb = self.arena.text("]");
                if let Some(args) = args {
                    let items: Vec<(Span, DocId)> = args
                        .iter()
                        .map(|a| (self.ast.expr(a.value).span, self.print_argument(a)))
                        .collect();
                    let list = self.print_delimited_list(
                        "(",
                        ")",
                        items,
                        self.ast.expr(member).span.end,
                        span.end,
                        false,
                    );
                    self.arena.concat(&[p, lb, m, rb, list])
                } else {
                    self.arena.concat(&[p, lb, m, rb])
                }
            }
            Expr::Record {
                name,
                fields,
                spread,
            } => {
                let prefix = match name.as_ref() {
                    Some(p) => self.print_path(p),
                    None => self.arena.empty(),
                };
                let search_start = name.as_ref().map_or(span.start, |p| p.span.end);
                let mut items: Vec<(Span, DocId)> = fields
                    .iter()
                    .map(|f| (f.name.span, self.print_value_field(f)))
                    .collect();
                if let Some(spread_id) = spread {
                    let dots = self.arena.text("..");
                    let expr_doc = self.print_expr(spread_id);
                    items.push((
                        self.ast.expr(spread_id).span,
                        self.arena.concat(&[dots, expr_doc]),
                    ));
                }
                let body =
                    self.print_delimited_list(".{", "}", items, search_start, span.end, true);
                self.arena.concat(&[prefix, body])
            }
            Expr::MappedRecord {
                name,
                storage,
                pattern,
                iterable,
                value,
            } => {
                let prefix = match name.as_ref() {
                    Some(p) => self.print_path(p),
                    None => self.arena.empty(),
                };
                let o = self.arena.text(".{ ");
                let st = self.print_storage(&storage, true);
                let lb = self.arena.text("[");
                let it = self.print_expr(iterable);
                let a = self.arena.text(" as ");
                let pat = self.print_pattern(pattern);
                let rb = self.arena.text("]: ");
                let v = self.print_expr(value);
                let c = self.arena.text(" }");
                self.arena
                    .concat(&[prefix, o, st, lb, it, a, pat, rb, v, c])
            }
            Expr::Array(items) => {
                let docs: Vec<(Span, DocId)> = items
                    .iter()
                    .map(|&e| (self.ast.expr(e).span, self.print_expr(e)))
                    .collect();
                self.print_delimited_list("[", "]", docs, span.start, span.end, false)
            }
            Expr::Tuple(items) => {
                let docs: Vec<(Span, DocId)> = items
                    .iter()
                    .map(|&e| (self.ast.expr(e).span, self.print_expr(e)))
                    .collect();
                self.print_delimited_list("(", ")", docs, span.start, span.end, false)
            }
            Expr::MappedTuple {
                pattern,
                iterable,
                value,
            } => {
                let o = self.arena.text("([");
                let it = self.print_expr(iterable);
                let a = self.arena.text(" as ");
                let pat = self.print_pattern(pattern);
                let rb = self.arena.text("]: ");
                let v = self.print_expr(value);
                let c = self.arena.text(")");
                self.arena.concat(&[o, it, a, pat, rb, v, c])
            }
            Expr::Map(entries) => {
                if entries.is_empty() && !self.comments.has_comment_in(span.start, span.end) {
                    self.arena.text("[:]")
                } else {
                    let docs: Vec<(Span, DocId)> = entries
                        .iter()
                        .map(|&(k, v)| {
                            let kd = self.print_expr(k);
                            let col = self.arena.text(": ");
                            let vd = self.print_expr(v);
                            (
                                self.ast.expr(k).span.join(self.ast.expr(v).span),
                                self.arena.concat(&[kd, col, vd]),
                            )
                        })
                        .collect();
                    self.print_delimited_list("[", "]", docs, span.start, span.end, false)
                }
            }
            Expr::Quote(ty_id) => {
                let l = self.arena.text("<");
                let t = self.print_type(ty_id);
                let r = self.arena.text(">");
                self.arena.concat(&[l, t, r])
            }
            Expr::Meta(inner) => {
                // Always emit a space after `meta` (mandatory before `(` per parser/expr.rs:156).
                let kw = self.arena.text("meta ");
                let e = self.print_expr(inner);
                self.arena.concat(&[kw, e])
            }
            Expr::MetaBlock { deps, body } => {
                let mut segs = vec![self.arena.text("meta(")];
                for (i, dep) in deps.iter().enumerate() {
                    if i > 0 {
                        segs.push(self.arena.text(", "));
                    }
                    segs.push(self.arena.owned(dep.value.clone()));
                }
                segs.push(self.arena.text(") "));
                segs.push(self.print_expr(body));
                self.arena.concat(&segs)
            }
            Expr::If {
                is_meta,
                condition,
                yes,
                no,
            } => self.print_if(is_meta, &condition, yes, no),
            Expr::RecurLoop {
                inits,
                spec,
                body,
                exit,
            } => {
                let mut parts = vec![self.arena.text("recur")];
                if !inits.is_empty() {
                    parts.push(self.arena.text(" "));
                    for (idx, init) in inits.iter().enumerate() {
                        if idx > 0 {
                            parts.push(self.arena.text(", "));
                        }
                        if let Some(m) = init.mode.as_str() {
                            parts.push(self.arena.text(m));
                            parts.push(self.arena.text(" "));
                        }
                        parts.push(self.print_expr(init.value));
                        parts.push(self.arena.text(" as "));
                        parts.push(self.print_pattern(init.pattern));
                    }
                }
                let body_start = self.ast.expr(body).span.start;
                self.append_loop_spec(&mut parts, &spec, body_start);
                let has_where = !spec.helpers.is_empty() || !spec.invariants.is_empty();
                let (leading_body, had_lb) =
                    self.comments
                        .emit_leading(&mut self.arena, body_start, false);
                if has_where || had_lb {
                    parts.push(self.arena.hard_line());
                    if had_lb {
                        parts.push(leading_body);
                    }
                } else {
                    parts.push(self.arena.text(" "));
                }
                parts.push(self.print_block(body, true));
                if let Some(exit) = exit {
                    parts.push(self.arena.text(" else "));
                    parts.push(self.print_block(exit, true));
                }
                self.arena.concat(&parts)
            }
            Expr::RecurJump { args } => {
                let kw = self.arena.text("recur");
                let docs: Vec<(Span, DocId)> = args
                    .iter()
                    .map(|arg| {
                        let start_span = arg
                            .name
                            .as_ref()
                            .map(|n| n.span)
                            .or(arg.mode_span)
                            .unwrap_or_else(|| self.ast.expr(arg.value).span);
                        let end_span = self.ast.expr(arg.value).span;
                        let mut parts = Vec::new();
                        if let Some(name) = &arg.name {
                            parts.push(self.arena.owned(name.value.clone()));
                            parts.push(self.arena.text(": "));
                        }
                        if let Some(m) = arg.mode.as_str() {
                            parts.push(self.arena.text(m));
                            parts.push(self.arena.text(" "));
                        }
                        parts.push(self.print_expr(arg.value));
                        (start_span.join(end_span), self.arena.concat(&parts))
                    })
                    .collect();
                let list = self.print_delimited_list("(", ")", docs, span.start, span.end, false);
                self.arena.concat(&[kw, list])
            }
            Expr::Match {
                is_meta,
                mode,
                value,
                arms,
            } => self.print_match(is_meta, mode, value, &arms, span),
            Expr::GuardMatch {
                is_meta,
                arms,
                helpers,
            } => self.print_guard_match(is_meta, &arms, &helpers, span),
            Expr::Closure {
                params,
                obligations,
                body,
            } => self.print_closure(&params, &obligations, body, span),
            Expr::Accessor(steps) => {
                let mut parts = vec![self.arena.text("\\")];
                for (safe, mem) in steps {
                    parts.push(self.arena.text(if safe { "?." } else { "." }));
                    parts.push(self.print_member(&mem));
                }
                self.arena.concat(&parts)
            }
            Expr::Transfer { kind, value } => {
                let kw = match kind {
                    Transfer::Return => "return",
                };
                if let Some(val) = value {
                    let k = self.arena.text(kw);
                    let sp = self.arena.text(" ");
                    let v = self.print_expr(val);
                    self.arena.concat(&[k, sp, v])
                } else {
                    self.arena.text(kw)
                }
            }
            Expr::Hole => self.arena.text("..."),
        };

        self.wrap_parens(doc, pdepth)
    }

    pub(super) fn print_block(&mut self, id: ExprId, always_multiline: bool) -> DocId {
        let spanned = self.ast.expr(id);
        let span = spanned.span;
        let Expr::Block {
            statements,
            helpers,
        } = spanned.value.clone()
        else {
            return self.print_expr(id);
        };

        let has_comments = self.comments.has_comment_in(span.start, span.end);
        if statements.is_empty() && helpers.is_empty() && !has_comments {
            return self.arena.text("{}");
        }

        // Single-line expression block preservation (e.g. `if c { <()> } else { <never> }`).
        if !always_multiline
            && helpers.is_empty()
            && !has_comments
            && statements.len() == 1
            && !self.tokens.has_newline_in_span(span)
            && let Some(&only) = statements.first()
            && let StmtKind::Expr(e_id) = self.ast.stmt(only).value.kind
            && self.ast.stmt(only).value.attrs.is_empty()
        {
            let inner = self.print_expr(e_id);
            let o = self.arena.text("{");
            let l1 = self.arena.line();
            let l2 = self.arena.line();
            let c = self.arena.text("}");
            let indented = self.arena.indent_concat(&[l1, inner]);
            return self.arena.group_concat(&[o, indented, l2, c]);
        }

        let helpers_start = helpers
            .first()
            .map_or(span.end, |&h| self.ast.stmt(h).span.start);
        let mut parts = vec![self.arena.text("{")];
        if !statements.is_empty() {
            let hl = self.arena.hard_line();
            let stmts_doc = self.print_stmt_list(&statements, span.start, helpers_start, true);
            let inner = self.arena.concat(&[hl, stmts_doc]);
            parts.push(self.arena.indent(inner));
        }

        self.append_where_helpers(&mut parts, &helpers, helpers_start, span.end);

        let (dangling, had_d) = self.comments.emit_dangling(
            &mut self.arena,
            span.end,
            !statements.is_empty() || !helpers.is_empty(),
        );
        if had_d {
            let extra = if statements.is_empty() && helpers.is_empty() {
                let hl = self.arena.hard_line();
                self.arena.concat(&[hl, dangling])
            } else {
                dangling
            };
            parts.push(self.arena.indent(extra));
        }
        parts.push(self.arena.hard_line());
        parts.push(self.arena.text("}"));
        self.arena.concat(&parts)
    }

    fn print_with_expr(
        &mut self,
        handlers: &[Handler],
        statements: &[StmtId],
        helpers: &[StmtId],
        span: Span,
    ) -> DocId {
        let mut parts = vec![self.arena.text("with {")];
        let mut inner = Vec::new();
        let stmts_start = statements
            .first()
            .map_or(span.end, |&s| self.ast.stmt(s).span.start);
        let prev_end = self.print_braced_item_entries(
            handlers,
            stmts_start,
            |this, h| h.operation.span.join(this.ast.expr(h.value).span),
            |this, h, _| this.print_handler(h),
            &mut inner,
        );

        let helpers_start = helpers
            .first()
            .map_or(span.end, |&h| self.ast.stmt(h).span.start);
        if !statements.is_empty() {
            if let Some(pe) = prev_end {
                if self.tokens.has_blank_line_between(pe, stmts_start) {
                    inner.push(self.arena.blank_line());
                } else {
                    inner.push(self.arena.hard_line());
                }
            } else {
                inner.push(self.arena.hard_line());
            }
            inner.push(self.print_stmt_list(statements, span.start, helpers_start, true));
        }

        let inner_doc = self.arena.concat(&inner);
        parts.push(self.arena.indent(inner_doc));

        self.append_where_helpers(&mut parts, helpers, helpers_start, span.end);

        let (dangling, had_d) = self.comments.emit_dangling(
            &mut self.arena,
            span.end,
            !handlers.is_empty() || !statements.is_empty() || !helpers.is_empty(),
        );
        if had_d {
            parts.push(self.arena.indent(dangling));
        }
        parts.push(self.arena.hard_line());
        parts.push(self.arena.text("}"));
        self.arena.concat(&parts)
    }

    fn print_binary(&mut self, op: crate::syntax::Name, left: ExprId, right: ExprId) -> DocId {
        let l = self.print_expr(left);
        let r_span = self.ast.expr(right).span;
        let (leading_r, had_lr) = self
            .comments
            .emit_leading(&mut self.arena, r_span.start, false);
        let r = self.print_expr(right);

        if op.value == "??" {
            // `??` allows line break before `??` (parser/expr.rs:78).
            let sp = self.arena.line();
            let o = self.arena.text("?? ");
            let tail = if had_lr {
                let hl = self.arena.hard_line();
                self.arena.indent_concat(&[sp, o, hl, leading_r, r])
            } else {
                self.arena.indent_concat(&[sp, o, r])
            };
            return self.arena.group_concat(&[l, tail]);
        }

        // All other binary/assign ops break AFTER the operator (parser/expr.rs:102).
        let sp_before = self.arena.text(" ");
        let o = self.arena.owned(op.value);
        let brk = if had_lr {
            let hl = self.arena.hard_line();
            self.arena.concat(&[hl, leading_r])
        } else {
            self.arena.line()
        };
        let tail = self.arena.indent_concat(&[brk, r]);
        self.arena.group_concat(&[l, sp_before, o, tail])
    }

    fn print_in_target(&mut self, target: &crate::syntax::InTarget) -> DocId {
        match target {
            crate::syntax::InTarget::Range {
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
            crate::syntax::InTarget::Expr(e) => self.print_expr(*e),
        }
    }

    fn print_pipeline_chain(&mut self, top: ExprId) -> DocId {
        enum PipeStepKind {
            Call {
                mode: Mode,
                target: ExprId,
                propagate: bool,
            },
            In {
                target: crate::syntax::InTarget,
            },
        }
        struct PipeStep {
            kind: PipeStepKind,
            pipe_span: Span,
        }
        let mut steps = Vec::new();
        let mut cur = top;
        loop {
            if cur != top && self.tokens.paren_depth(self.ast.expr(cur).span, false) > 0 {
                break;
            }
            match self.ast.expr(cur).value.clone() {
                Expr::Pipeline {
                    value,
                    pipe_span,
                    mode,
                    target,
                    propagate,
                    ..
                } => {
                    steps.push(PipeStep {
                        kind: PipeStepKind::Call {
                            mode,
                            target,
                            propagate,
                        },
                        pipe_span,
                    });
                    cur = value;
                }
                Expr::In {
                    value,
                    target,
                    pipe_span: Some(pipe_span),
                } => {
                    steps.push(PipeStep {
                        kind: PipeStepKind::In { target },
                        pipe_span,
                    });
                    cur = value;
                }
                _ => break,
            }
        }
        steps.reverse();

        let root_span = self.ast.expr(cur).span;
        let root_doc = self.print_expr(cur);
        let top_span = self.ast.expr(top).span;
        let force_break = (steps.len() >= 2 && self.tokens.has_newline_in_span(top_span))
            || self.comments.has_comment_in(root_span.end, top_span.end);

        let mut tail = Vec::new();
        for step in steps {
            let (leading, had_l) =
                self.comments
                    .emit_leading(&mut self.arena, step.pipe_span.start, false);
            if had_l {
                tail.push(self.arena.hard_line());
                tail.push(leading);
            } else {
                tail.push(self.arena.line());
            }
            tail.push(self.arena.text("|> "));
            match step.kind {
                PipeStepKind::Call {
                    mode,
                    target,
                    propagate,
                } => {
                    if let Some(m) = mode.as_str() {
                        tail.push(self.arena.text(m));
                        tail.push(self.arena.text(" "));
                    }
                    tail.push(self.print_expr(target));
                    if propagate {
                        tail.push(self.arena.text("?"));
                    }
                }
                PipeStepKind::In { target } => {
                    let l = self.arena.text("in(");
                    let t = self.print_in_target(&target);
                    let r = self.arena.text(")");
                    tail.push(self.arena.concat(&[l, t, r]));
                }
            }
        }
        let tail_doc = self.arena.indent_concat(&tail);
        self.arena
            .group_concat_forced(&[root_doc, tail_doc], force_break)
    }

    fn print_call(&mut self, callee: ExprId, args: &[Argument], span: Span) -> DocId {
        let callee_span = self.ast.expr(callee).span;
        let callee_doc = self.print_expr(callee);

        // Check for trailing closure syntax (`f(a) \x -> ...`, `f() \x -> ...`, `f \x -> ...`).
        if let Some(last) = args.last()
            && last.name.is_none()
            && last.mode == Mode::Plain
            && self
                .tokens
                .has_trailing_closure(self.ast.expr(last.value).span.start)
        {
            let closure_span = self.ast.expr(last.value).span;
            let init = args.get(..args.len().saturating_sub(1)).unwrap_or(&[]);
            let mut parts = vec![callee_doc];
            if !init.is_empty() {
                let items: Vec<(Span, DocId)> = init
                    .iter()
                    .map(|a| (self.ast.expr(a.value).span, self.print_argument(a)))
                    .collect();
                parts.push(self.print_delimited_list(
                    "(",
                    ")",
                    items,
                    callee_span.end,
                    closure_span.start,
                    false,
                ));
            } else if self
                .tokens
                .has_empty_parens_before_trailing_closure(callee_span.end, closure_span.start)
            {
                parts.push(self.arena.text("()"));
            }
            parts.push(self.arena.text(" "));
            parts.push(self.print_expr(last.value));
            return self.arena.concat(&parts);
        }

        // Block-hugging final argument (`derive(u, \mut d -> { ... })`): if no trailing comma
        // and no comments between args, and final arg is a block-bodied closure/record/array/match/with,
        // keep the call header flat when it fits.
        let has_trailing = self
            .tokens
            .has_trailing_comma_in(callee_span.end, span.end, "(");
        if !has_trailing
            && !args.is_empty()
            && let Some(last) = args.last()
            && self.is_huggable_arg(last.value)
            && !self
                .comments
                .has_comment_in(callee_span.end, self.ast.expr(last.value).span.start)
        {
            let mut parts = vec![callee_doc, self.arena.text("(")];
            for (idx, arg) in args.iter().enumerate() {
                if idx > 0 {
                    parts.push(self.arena.text(", "));
                }
                parts.push(self.print_argument(arg));
            }
            parts.push(self.arena.text(")"));
            return self.arena.concat(&parts);
        }

        let items: Vec<(Span, DocId)> = args
            .iter()
            .map(|a| (self.ast.expr(a.value).span, self.print_argument(a)))
            .collect();
        let args_doc = self.print_delimited_list("(", ")", items, callee_span.end, span.end, false);
        self.arena.concat(&[callee_doc, args_doc])
    }

    fn is_huggable_arg(&self, expr_id: ExprId) -> bool {
        match &self.ast.expr(expr_id).value {
            Expr::Closure { body, .. } => matches!(self.ast.expr(*body).value, Expr::Block { .. }),
            Expr::Block { .. } | Expr::With { .. } | Expr::Match { .. } => true,
            _ => false,
        }
    }

    fn print_argument(&mut self, arg: &Argument) -> DocId {
        let mut parts = Vec::new();
        if let Some(name) = &arg.name {
            parts.push(self.arena.owned(name.value.clone()));
            parts.push(self.arena.text(": "));
        }
        if let Some(m) = arg.mode.as_str() {
            parts.push(self.arena.text(m));
            parts.push(self.arena.text(" "));
        }
        parts.push(self.print_expr(arg.value));
        self.arena.concat(&parts)
    }

    fn print_value_field(&mut self, f: &ValueField) -> DocId {
        let mut parts = Vec::new();
        parts.push(self.print_storage(&f.storage, true));
        parts.push(self.arena.owned(f.name.value.clone()));
        if let Some(val) = f.value {
            parts.push(self.arena.text(": "));
            parts.push(self.print_expr(val));
        }
        self.arena.concat(&parts)
    }

    fn print_condition_item(&mut self, item: &crate::syntax::ConditionItem) -> DocId {
        match item {
            crate::syntax::ConditionItem::Expr(e) => self.print_expr(*e),
            crate::syntax::ConditionItem::Let {
                mode,
                pattern,
                value,
                ..
            } => {
                let mut parts = vec![self.arena.text("let ")];
                if let Some(m) = mode.as_str() {
                    parts.push(self.arena.text(m));
                    parts.push(self.arena.text(" "));
                }
                parts.push(self.print_pattern(*pattern));
                parts.push(self.arena.text(" = "));
                parts.push(self.print_expr(*value));
                self.arena.concat(&parts)
            }
        }
    }

    fn print_condition(&mut self, cond: &Condition) -> DocId {
        if let [single] = cond.items.as_slice() {
            return self.print_condition_item(single);
        }
        let mut parts = Vec::new();
        for (idx, item) in cond.items.iter().enumerate() {
            if idx == 0 {
                parts.push(self.print_condition_item(item));
            } else {
                let item_span = match item {
                    crate::syntax::ConditionItem::Expr(e) => self.ast.expr(*e).span,
                    crate::syntax::ConditionItem::Let { span, .. } => *span,
                };
                let (leading, had_l) =
                    self.comments
                        .emit_leading(&mut self.arena, item_span.start, false);
                let mut tail = vec![self.arena.text(" &&")];
                if had_l {
                    tail.push(self.arena.hard_line());
                    tail.push(leading);
                } else {
                    tail.push(self.arena.line());
                }
                tail.push(self.print_condition_item(item));
                parts.push(self.arena.indent_concat(&tail));
            }
        }
        self.arena.group_concat(&parts)
    }

    fn print_if(
        &mut self,
        is_meta: bool,
        condition: &Condition,
        yes: ExprId,
        no: Option<ExprId>,
    ) -> DocId {
        let mut parts = Vec::new();
        if is_meta {
            parts.push(self.arena.text("meta "));
        }
        parts.push(self.arena.text("if "));
        parts.push(self.print_condition(condition));
        parts.push(self.arena.text(" "));

        // If either branch is already multi-line or the whole `if ... else ...` expression is long,
        // keep both branches uniformly multi-line instead of half-inline / half-multiline.
        let yes_span = self.ast.expr(yes).span;
        let no_span = no.map(|n| self.ast.expr(n).span);
        let total_span = no_span.map_or(yes_span, |ns| yes_span.join(ns));
        let force_multiline_branches = self.tokens.has_newline_in_span(yes_span)
            || no_span.is_some_and(|ns| self.tokens.has_newline_in_span(ns))
            || total_span.end.saturating_sub(total_span.start) > 80;

        parts.push(self.print_block(yes, force_multiline_branches));
        if let Some(no_id) = no {
            let no_span = self.ast.expr(no_id).span;
            let (leading, had_l) =
                self.comments
                    .emit_leading(&mut self.arena, no_span.start, false);
            if had_l {
                parts.push(self.arena.hard_line());
                parts.push(leading);
                parts.push(self.arena.text("else "));
            } else {
                parts.push(self.arena.text(" else "));
            }
            parts.push(self.print_block(no_id, force_multiline_branches));
        }
        self.arena.concat(&parts)
    }

    fn print_match(
        &mut self,
        is_meta: bool,
        mode: Mode,
        value: ExprId,
        arms: &[MatchArm],
        span: Span,
    ) -> DocId {
        let mut parts = Vec::new();
        if is_meta {
            parts.push(self.arena.text("meta "));
        }
        parts.push(self.arena.text("match "));
        if let Some(m) = mode.as_str() {
            parts.push(self.arena.text(m));
            parts.push(self.arena.text(" "));
        }
        parts.push(self.print_expr(value));

        let open_start = self.ast.expr(value).span.end;
        parts.push(self.print_braced_items(
            open_start,
            span.end,
            arms,
            |this, arm| {
                this.ast
                    .pattern(arm.pattern)
                    .span
                    .join(this.ast.expr(arm.body).span)
            },
            |this, arm, _| {
                let mut arm_parts = Vec::new();
                arm_parts.push(this.print_pattern(arm.pattern));
                if let Some(g) = &arm.guard {
                    arm_parts.push(this.arena.text(" if "));
                    arm_parts.push(this.print_condition(g));
                }
                arm_parts.push(this.arena.text(" ->"));
                let body_is_block = matches!(
                    this.ast.expr(arm.body).value,
                    Expr::Block { .. } | Expr::Match { .. } | Expr::With { .. }
                );
                let body_doc = this.print_expr(arm.body);
                if body_is_block {
                    arm_parts.push(this.arena.text(" "));
                    arm_parts.push(body_doc);
                    this.arena.concat(&arm_parts)
                } else {
                    let l = this.arena.line();
                    let tail = this.arena.indent_concat(&[l, body_doc]);
                    arm_parts.push(tail);
                    this.arena.group_concat(&arm_parts)
                }
            },
        ));
        self.arena.concat(&parts)
    }

    fn print_guard_match(
        &mut self,
        is_meta: bool,
        arms: &[GuardArm],
        helpers: &[StmtId],
        span: Span,
    ) -> DocId {
        let mut parts = Vec::new();
        if is_meta {
            parts.push(self.arena.text("meta "));
        }
        if arms.is_empty()
            && helpers.is_empty()
            && !self.comments.has_comment_in(span.start, span.end)
        {
            parts.push(self.arena.text("match {}"));
            return self.arena.concat(&parts);
        }
        parts.push(self.arena.text("match {"));
        let helpers_start = helpers
            .first()
            .map_or(span.end, |&h| self.ast.stmt(h).span.start);
        let arms_limit = helpers
            .first()
            .and_then(|&h| {
                self.tokens
                    .prev_where_keyword_start(self.ast.stmt(h).span.start)
            })
            .unwrap_or(helpers_start);
        if !arms.is_empty() {
            let mut inner = Vec::new();
            self.print_braced_item_entries(
                arms,
                arms_limit,
                |this, arm| match arm {
                    GuardArm::Wildcard(e) => {
                        let e_span = this.ast.expr(*e).span;
                        Span::new(
                            e_span.file,
                            this.tokens.wildcard_arm_start(e_span.start),
                            e_span.end,
                        )
                    }
                    GuardArm::Cond {
                        condition,
                        body: arm_body,
                    } => condition.span.join(this.ast.expr(*arm_body).span),
                },
                |this, arm, _| match arm {
                    GuardArm::Wildcard(e) => {
                        let p = this.arena.text("_ -> ");
                        let b = this.print_expr(*e);
                        this.arena.concat(&[p, b])
                    }
                    GuardArm::Cond {
                        condition,
                        body: arm_body,
                    } => {
                        let c = this.print_condition(condition);
                        let a = this.arena.text(" -> ");
                        let b = this.print_expr(*arm_body);
                        this.arena.concat(&[c, a, b])
                    }
                },
                &mut inner,
            );
            let inner_doc = self.arena.concat(&inner);
            parts.push(self.arena.indent(inner_doc));
        }
        self.append_where_helpers(&mut parts, helpers, helpers_start, span.end);
        let (dangling, had_d) = self.comments.emit_dangling(
            &mut self.arena,
            span.end,
            !arms.is_empty() || !helpers.is_empty(),
        );
        if had_d {
            let extra = if arms.is_empty() && helpers.is_empty() {
                let hl = self.arena.hard_line();
                self.arena.concat(&[hl, dangling])
            } else {
                dangling
            };
            parts.push(self.arena.indent(extra));
        }
        parts.push(self.arena.hard_line());
        parts.push(self.arena.text("}"));
        self.arena.concat(&parts)
    }

    fn print_closure(
        &mut self,
        params: &[Parameter],
        obligations: &Obligations,
        body: ExprId,
        span: Span,
    ) -> DocId {
        let mut parts = vec![self.arena.text("\\")];
        for (i, p) in params.iter().enumerate() {
            if i > 0 {
                parts.push(self.arena.text(", "));
            }
            parts.push(self.print_parameter(p));
        }
        let ob_doc = self.print_obligations(obligations, self.ast.expr(body).span.start);
        if ob_doc != self.arena.empty() {
            if !params.is_empty() {
                parts.push(self.arena.text(" "));
            }
            parts.push(ob_doc);
        }
        if !params.is_empty() || ob_doc != self.arena.empty() {
            parts.push(self.arena.text(" "));
        }
        parts.push(self.arena.text("->"));
        let body_is_block = matches!(self.ast.expr(body).value, Expr::Block { .. });
        let body_doc = self.print_expr(body);
        if body_is_block || self.tokens.has_newline_in_span(span) && body_is_block {
            parts.push(self.arena.text(" "));
            parts.push(body_doc);
            self.arena.concat(&parts)
        } else {
            let l = self.arena.line();
            let tail = self.arena.indent_concat(&[l, body_doc]);
            parts.push(tail);
            self.arena.group_concat(&parts)
        }
    }
}
