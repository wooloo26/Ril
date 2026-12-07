use lang_source::span::Span;

use crate::{
    fmt::doc::DocId,
    syntax::{
        Expr, Function, GenericArg, GenericParam, Handler, Import, ImportTarget, LoopSpec, Mode,
        Name, Obligations, Parameter, Signature, StateClause, StateKind, StmtId, StmtKind, Storage,
        Type, TypeDecl, TypeDefinition, TypeId, TypeKind, Variant,
    },
};

use super::Printer;

impl<'src, 'a> Printer<'src, 'a> {
    pub(super) fn print_stmt(&mut self, id: StmtId) -> DocId {
        let spanned = self.ast.stmt(id);
        let stmt_span = spanned.span;
        let stmt = spanned.value.clone();
        let mut parts = Vec::new();

        if !stmt.attrs.is_empty() {
            let attrs_doc = self.print_meta_attrs(stmt_span.start, stmt_span.end, &stmt.attrs);
            parts.push(attrs_doc);
            parts.push(self.arena.hard_line());
        }

        let vis = self.print_visibility(stmt.visibility);
        match stmt.kind {
            StmtKind::Function(fun) => {
                let d = self.print_function(vis, &fun, stmt_span, false);
                parts.push(d);
            }
            StmtKind::Type(decl) => {
                let d = self.print_type_decl(vis, &decl, stmt_span);
                parts.push(d);
            }
            StmtKind::Effect {
                name,
                generics,
                operations,
                spreads,
            } => {
                let d = self.print_effect(vis, &name, &generics, &operations, &spreads, stmt_span);
                parts.push(d);
            }
            StmtKind::Sub { name, items } => {
                let d = self.print_sub(vis, &name, &items, stmt_span);
                parts.push(d);
            }
            StmtKind::Import(import) => {
                let d = self.print_import(vis, &import, stmt_span);
                parts.push(d);
            }
            StmtKind::Resource(res) => {
                let raw = self
                    .source
                    .text()
                    .get(res.path_span.start..res.path_span.end)
                    .unwrap_or("");
                let path_text = if raw.starts_with('"') && raw.ends_with('"') {
                    raw.to_owned()
                } else {
                    format!("\"{}\"", res.path_raw)
                };
                let segs = [
                    vis,
                    self.arena.text("use "),
                    self.arena.owned(path_text),
                    self.arena.text(" as "),
                    self.arena.owned(res.name.value.clone()),
                    self.arena.text(": "),
                    self.arena.text(match res.kind {
                        crate::syntax::ResourceKind::Str => "str",
                        crate::syntax::ResourceKind::Bytes => "bytes",
                    }),
                ];
                let d = self.arena.concat(&segs);
                parts.push(d);
            }
            StmtKind::Binding(binding) => {
                let d = self.print_binding(vis, &binding);
                parts.push(d);
            }
            StmtKind::Defer(expr_id) => {
                let kw = self.arena.text("defer ");
                let e = self.print_expr(expr_id);
                parts.push(self.arena.concat(&[kw, e]));
            }
            StmtKind::With(handler) => {
                let kw = self.arena.text("with ");
                let h = self.print_handler(&handler);
                parts.push(self.arena.concat(&[kw, h]));
            }
            StmtKind::WithExpr { expr, .. } => {
                let kw = self.arena.text("with ");
                let e = self.print_expr(expr);
                parts.push(self.arena.concat(&[kw, e]));
            }
            StmtKind::Expr(expr_id) => {
                let e = self.print_expr(expr_id);
                parts.push(e);
            }
            StmtKind::Error => {
                let raw = self.tokens.raw_slice(stmt_span);
                parts.push(self.arena.raw_text(raw));
            }
        }

        self.arena.concat(&parts)
    }

    fn print_function(
        &mut self,
        vis: DocId,
        fun: &Function,
        stmt_span: Span,
        is_eff_op: bool,
    ) -> DocId {
        let mut header_prefix = vec![vis];
        if fun.is_meta {
            header_prefix.push(self.arena.text("meta "));
        }
        if fun.signature.is_ctl {
            header_prefix.push(self.arena.text("ctl "));
        } else {
            header_prefix.push(self.arena.text("fn "));
        }
        header_prefix.push(self.arena.owned(fun.name.value.clone()));

        if !fun.generics.is_empty() {
            let gen_doc = self.print_generic_params(
                &fun.generics,
                fun.name.span.end,
                fun.signature.params_close_span.start,
            );
            header_prefix.push(gen_doc);
        }

        let params_start = fun
            .generics
            .last()
            .map_or(fun.name.span.end, |g| g.name.span.end);
        let has_sig_where = !fun.helpers.is_empty() || !fun.signature.where_proofs.is_empty();
        let sig_doc = self.print_signature_parts(
            &fun.signature,
            params_start,
            is_eff_op,
            fun.body.is_some() && !has_sig_where,
        );
        header_prefix.push(sig_doc);

        let mut parts = vec![self.arena.group_concat(&header_prefix)];

        if has_sig_where {
            let body_start = fun
                .body
                .map_or(stmt_span.end, |b| self.ast.expr(b).span.start);
            self.append_where_clause(
                &mut parts,
                &fun.helpers,
                &fun.signature.where_proofs,
                body_start,
            );
        }

        if let Some(body_id) = fun.body {
            let body_span = self.ast.expr(body_id).span;
            let (leading_body, had_lb) =
                self.comments
                    .emit_leading(&mut self.arena, body_span.start, false);
            if has_sig_where || had_lb {
                parts.push(self.arena.hard_line());
                if had_lb {
                    parts.push(leading_body);
                }
            } else {
                // If signature tail broke into multiple lines, `{` drops to its own flush line;
                // otherwise `{` sits after a single space on the same line.
                let sp = self.arena.text(" ");
                parts.push(sp);
            }
            let body_doc = self.print_block(body_id, true);
            parts.push(body_doc);
        }

        self.arena.concat(&parts)
    }

    pub(super) fn append_loop_spec(
        &mut self,
        parts: &mut Vec<DocId>,
        spec: &LoopSpec,
        body_start: usize,
    ) {
        self.append_where_clause(parts, &spec.helpers, &spec.invariants, body_start);
    }

    pub(super) fn print_signature_parts(
        &mut self,
        sig: &Signature,
        params_search_start: usize,
        _types_only: bool,
        _followed_by_block: bool,
    ) -> DocId {
        let param_items: Vec<(Span, DocId)> = sig
            .params
            .iter()
            .map(|p| {
                let span = self.param_span(p);
                (span, self.print_parameter(p))
            })
            .collect();
        let params_doc = self.print_delimited_list(
            "(",
            ")",
            param_items,
            params_search_start,
            sig.params_close_span.end,
            false,
        );

        let mut tail_parts = Vec::new();
        let ob_doc = self.print_obligations(&sig.obligations, sig.arrow_span.start);
        if ob_doc != self.arena.empty() {
            tail_parts.push(self.arena.line());
            tail_parts.push(ob_doc);
        }

        tail_parts.push(self.arena.line());
        tail_parts.push(self.arena.text("-> "));
        if sig.result_mode != Mode::Plain {
            tail_parts.push(self.print_return_mode(sig.result_mode, &sig.result_sources));
            tail_parts.push(self.arena.text(" "));
        }
        if let Some(result) = sig.result {
            let ret_ty = self.print_type(result);
            tail_parts.push(ret_ty);
        }

        for (idx, guard) in sig.guards.iter().enumerate() {
            let g_span = guard.span;
            let (leading, had) = self
                .comments
                .emit_leading(&mut self.arena, g_span.start, false);
            if had {
                tail_parts.push(self.arena.hard_line());
                tail_parts.push(leading);
            } else if sig.result.is_some() || idx > 0 {
                tail_parts.push(self.arena.line());
            }
            tail_parts.push(self.arena.text("|> "));
            let g_doc = self.print_path(guard);
            tail_parts.push(g_doc);
        }

        let tail_inner = self.arena.concat(&tail_parts);
        let tail_indented = self.arena.indent(tail_inner);
        let tail_group = self.arena.group(tail_indented);
        self.arena.concat(&[params_doc, tail_group])
    }

    pub(super) fn print_return_mode(&mut self, mode: Mode, sources: &[Name]) -> DocId {
        match mode {
            Mode::New => self.arena.text("new"),
            Mode::Infer => self.arena.text("infer"),
            Mode::Ref | Mode::Shared => {
                let kw = if mode == Mode::Ref { "ref(" } else { "^mut(" };
                let mut parts = vec![self.arena.text(kw)];
                for (i, src) in sources.iter().enumerate() {
                    if i > 0 {
                        parts.push(self.arena.text(" | "));
                    }
                    parts.push(self.arena.owned(src.value.clone()));
                }
                parts.push(self.arena.text(")"));
                self.arena.concat(&parts)
            }
            _ => self.arena.empty(),
        }
    }

    pub(super) fn print_obligations(&mut self, ob: &Obligations, limit_end: usize) -> DocId {
        if ob.open_effects
            && !ob.direct_open_effects
            && ob.open_state
            && ob.effects.is_empty()
            && ob.state.is_empty()
        {
            return self.arena.text("@&");
        }
        let mut parts = Vec::new();
        for eff in &ob.effects {
            if !parts.is_empty() {
                parts.push(self.arena.text(" "));
            }
            parts.push(self.arena.text("@"));
            parts.push(self.print_path(eff));
        }
        if ob.direct_open_effects {
            if !parts.is_empty() {
                parts.push(self.arena.text(" "));
            }
            parts.push(self.arena.text("@fn"));
        }
        if ob.open_effects {
            if !parts.is_empty() {
                parts.push(self.arena.text(" "));
            }
            parts.push(self.arena.text("@"));
        }
        if ob.open_state {
            if !parts.is_empty() {
                parts.push(self.arena.text(" "));
            }
            parts.push(self.arena.text("&"));
        }
        for clause in &ob.state {
            if !parts.is_empty() {
                parts.push(self.arena.text(" "));
            }
            parts.push(self.print_state_clause(clause, limit_end));
        }
        self.arena.concat(&parts)
    }

    fn print_state_clause(&mut self, clause: &StateClause, _limit_end: usize) -> DocId {
        match clause.kind {
            StateKind::Share => self.arena.text("&^mut"),
            StateKind::Capture => self.arena.text("&capture"),
            StateKind::Environment => {
                if clause.bindings.is_empty() {
                    return self.arena.text("&up");
                }
                let items: Vec<(Span, DocId)> = clause
                    .bindings
                    .iter()
                    .map(|(storage, path)| {
                        let d = if path.segments.is_empty() && storage.mode == Mode::Ref {
                            self.arena.text("ref")
                        } else {
                            let s = self.print_storage(storage, true);
                            let p = self.print_path(path);
                            self.arena.concat(&[s, p])
                        };
                        (path.span, d)
                    })
                    .collect();
                self.print_delimited_list(
                    "&up(",
                    ")",
                    items,
                    clause.span.start,
                    clause.span.end,
                    false,
                )
            }
            StateKind::Return => {
                let items: Vec<(Span, DocId)> = clause
                    .bindings
                    .iter()
                    .map(|(storage, path)| {
                        let s = self.print_storage(storage, true);
                        let p = self.print_path(path);
                        (path.span, self.arena.concat(&[s, p]))
                    })
                    .collect();
                self.print_delimited_list(
                    "&return(",
                    ")",
                    items,
                    clause.span.start,
                    clause.span.end,
                    false,
                )
            }
        }
    }

    fn param_span(&self, p: &Parameter) -> Span {
        if let Some(span) = p.mode_span {
            return span;
        }
        if let Some(pat) = p.pattern {
            return self.ast.pattern(pat).span;
        }
        if let Some(name) = &p.name {
            return name.span;
        }
        if let Some(ty) = p.ty {
            return self.ast.ty(ty).span;
        }
        Span::default()
    }

    pub(super) fn print_parameter(&mut self, p: &Parameter) -> DocId {
        let mut parts = Vec::new();
        if p.is_meta {
            parts.push(self.arena.text("meta "));
        }
        if let Some(m) = p.mode.as_str() {
            parts.push(self.arena.text(m));
            parts.push(self.arena.text(" "));
        }
        if let Some(pat) = p.pattern {
            parts.push(self.print_pattern(pat));
        } else if let Some(name) = &p.name {
            parts.push(self.arena.owned(name.value.clone()));
        }
        if let Some(ty) = p.ty {
            if p.name.is_some() || p.pattern.is_some() {
                if matches!(self.ast.ty(ty).value, Type::Refined(None, _)) {
                    parts.push(self.arena.text(" "));
                } else {
                    parts.push(self.arena.text(": "));
                }
            }
            parts.push(self.print_type(ty));
        }
        for guard in &p.guards {
            parts.push(self.arena.text(" |> "));
            parts.push(self.print_path(guard));
        }
        if let Some(def) = p.default {
            parts.push(self.arena.text(" = "));
            parts.push(self.print_expr(def));
        }
        self.arena.concat(&parts)
    }

    pub(super) fn print_generic_params(
        &mut self,
        params: &[GenericParam],
        search_start: usize,
        limit_end: usize,
    ) -> DocId {
        let items: Vec<(Span, DocId)> = params
            .iter()
            .map(|g| {
                let mut parts = Vec::new();
                if g.is_effect {
                    parts.push(self.arena.text("@"));
                }
                parts.push(self.arena.owned(g.name.value.clone()));
                if g.is_effect && g.direct_only {
                    parts.push(self.arena.text(": fn"));
                }
                if !g.bound.is_empty() {
                    parts.push(self.arena.text(": "));
                    for (i, &b) in g.bound.iter().enumerate() {
                        if i > 0 {
                            parts.push(self.arena.text(" | "));
                        }
                        parts.push(self.print_type(b));
                    }
                }
                for guard in &g.guards {
                    parts.push(self.arena.text(" |> "));
                    parts.push(self.print_path(guard));
                }
                if let Some(def) = &g.default {
                    parts.push(self.arena.text(" = "));
                    parts.push(self.print_generic_arg(def));
                }
                (g.name.span, self.arena.concat(&parts))
            })
            .collect();
        self.print_delimited_list("<", ">", items, search_start, limit_end, false)
    }

    pub(super) fn print_generic_arg(&mut self, arg: &GenericArg) -> DocId {
        match arg {
            GenericArg::Type(t) => self.print_type(*t),
            GenericArg::Value(e) => self.print_expr(*e),
            GenericArg::Mode(s) => {
                if !s.variable && s.mode == Mode::Plain && s.mode_path.is_none() && !s.bind_mode {
                    self.arena.text("let")
                } else {
                    self.print_storage(s, false)
                }
            }
            GenericArg::Effect(paths, _) => {
                if paths.is_empty() {
                    self.arena.text("@()")
                } else {
                    let mut parts = Vec::new();
                    for (i, path) in paths.iter().enumerate() {
                        if i > 0 {
                            parts.push(self.arena.text(" "));
                        }
                        parts.push(self.arena.text("@"));
                        parts.push(self.print_path(path));
                    }
                    self.arena.concat(&parts)
                }
            }
        }
    }

    fn print_type_decl(&mut self, vis: DocId, decl: &TypeDecl, stmt_span: Span) -> DocId {
        let mut parts = vec![vis];
        if decl.is_linear {
            parts.push(self.arena.text("linear "));
        }
        parts.push(self.arena.text("type "));
        parts.push(self.arena.owned(decl.name.value.clone()));
        if !decl.generics.is_empty() {
            parts.push(self.print_generic_params(
                &decl.generics,
                decl.name.span.end,
                stmt_span.end,
            ));
        }

        match &decl.definition {
            TypeDefinition::Unit => {}
            TypeDefinition::Sealed => {
                parts.push(self.arena.text("(sub)"));
            }
            TypeDefinition::BuiltinFunction(params, ret_id) => {
                if !params.is_empty() {
                    parts.push(self.print_generic_params(
                        params,
                        decl.name.span.end,
                        stmt_span.end,
                    ));
                }
                parts.push(self.arena.text(" -> "));
                parts.push(self.print_type(*ret_id));
            }
            TypeDefinition::Data(ty_id) => {
                if decl.kind == TypeKind::Alias {
                    parts.push(self.arena.text(" = "));
                    let ty_doc = self.print_type(*ty_id);
                    parts.push(ty_doc);
                } else {
                    let payload_start = decl
                        .generics
                        .last()
                        .map_or(decl.name.span.end, |g| g.name.span.end);
                    let ty_node = self.ast.ty(*ty_id);
                    let rep_prefix = decl.rep_vis.as_str().map(|s| format!("{s} "));
                    if let Type::Tuple(elems) = &ty_node.value
                        && self.tokens.nominal_tuple_is_unwrapped(payload_start)
                    {
                        let elems = elems.clone();
                        let items: Vec<(Span, DocId)> = elems
                            .iter()
                            .enumerate()
                            .map(|(idx, (st, tid))| {
                                let s = self.print_storage(st, true);
                                let t = self.print_type(*tid);
                                let doc = if idx == 0
                                    && let Some(prefix) = &rep_prefix
                                {
                                    let p = self.arena.owned(prefix.clone());
                                    self.arena.concat(&[p, s, t])
                                } else {
                                    self.arena.concat(&[s, t])
                                };
                                (self.ast.ty(*tid).span, doc)
                            })
                            .collect();
                        parts.push(self.print_delimited_list(
                            "(",
                            ")",
                            items,
                            payload_start,
                            stmt_span.end,
                            false,
                        ));
                    } else {
                        let ty_doc = self.print_type(*ty_id);
                        let p = self.arena.text("(");
                        let q = self.arena.text(")");
                        if let Some(prefix) = rep_prefix {
                            let rp = self.arena.owned(prefix);
                            parts.push(self.arena.concat(&[p, rp, ty_doc, q]));
                        } else {
                            parts.push(self.arena.concat(&[p, ty_doc, q]));
                        }
                    }
                }
            }
            TypeDefinition::Function(params, body_id) => {
                parts.push(self.arena.text(" = \\"));
                for (i, g) in params.iter().enumerate() {
                    if i > 0 {
                        parts.push(self.arena.text(", "));
                    }
                    parts.push(self.arena.owned(g.name.value.clone()));
                    if !g.bound.is_empty() {
                        parts.push(self.arena.text(": "));
                        for (j, &b) in g.bound.iter().enumerate() {
                            if j > 0 {
                                parts.push(self.arena.text(" | "));
                            }
                            parts.push(self.print_type(b));
                        }
                    }
                    for guard in &g.guards {
                        parts.push(self.arena.text(" |> "));
                        parts.push(self.print_path(guard));
                    }
                }
                let body_is_block_or_match = matches!(
                    self.ast.expr(*body_id).value,
                    Expr::Block { .. } | Expr::Match { .. } | Expr::With { .. }
                );
                let body_doc = self.print_expr(*body_id);
                if body_is_block_or_match {
                    parts.push(self.arena.text(" -> "));
                    parts.push(body_doc);
                } else {
                    parts.push(self.arena.text(" ->"));
                    let l = self.arena.line();
                    let tail = self.arena.indent_concat(&[l, body_doc]);
                    parts.push(tail);
                    let grouped = self.arena.group_concat(&parts);
                    parts = vec![grouped];
                }
            }
            TypeDefinition::Sum(variants) => {
                if let Some(vis_str) = decl.rep_vis.as_str() {
                    parts.push(self.arena.text(" "));
                    parts.push(self.arena.text(vis_str));
                }
                let open_pos =
                    self.tokens
                        .find_bracket_span(decl.name.span.end, stmt_span.end, "{");
                let close_byte = open_pos.map_or(stmt_span.end, |(_, c)| c);
                parts.push(self.print_braced_items(
                    decl.name.span.end,
                    close_byte,
                    variants,
                    Self::variant_span,
                    Self::print_variant,
                ));
            }
        }

        if !decl.guards.is_empty() {
            let mut guard_parts = Vec::new();
            for guard in &decl.guards {
                guard_parts.push(self.arena.line());
                guard_parts.push(self.arena.text("|> "));
                guard_parts.push(self.print_path(guard));
            }
            let g_concat = self.arena.concat(&guard_parts);
            let g_indent = self.arena.indent(g_concat);
            parts.push(self.arena.group(g_indent));
        }

        self.arena.concat(&parts)
    }

    fn variant_span(&self, variant: &Variant) -> Span {
        match variant {
            Variant::Constructor {
                name,
                payload,
                attrs,
            } => {
                let start = attrs
                    .first()
                    .map_or(name.span.start, |&a| self.ast.expr(a).span.start);
                let end = payload
                    .as_ref()
                    .and_then(|p| p.last())
                    .map_or(name.span.end, |&t| self.ast.ty(t).span.end);
                Span::new(name.span.file, start, end)
            }
            Variant::Spread(t) => self.ast.ty(*t).span,
        }
    }

    fn print_variant(&mut self, variant: &Variant, next_limit: usize) -> DocId {
        match variant {
            Variant::Constructor {
                name,
                payload,
                attrs,
            } => {
                let mut parts = Vec::new();
                if !attrs.is_empty() {
                    let attr_start = attrs.first().map_or(name.span.start, |&a| {
                        self.ast.expr(a).span.start.saturating_sub(5)
                    });
                    parts.push(self.print_meta_attrs(attr_start, name.span.start, attrs));
                    parts.push(self.arena.hard_line());
                }
                parts.push(self.arena.owned(name.value.clone()));
                if let Some(types) = payload {
                    if types.len() == 1
                        && let Some(&only) = types.first()
                        && matches!(self.ast.ty(only).value, Type::Unit)
                        && self.tokens.variant_has_empty_parens(name.span.end)
                    {
                        parts.push(self.arena.text("()"));
                    } else {
                        let items: Vec<(Span, DocId)> = types
                            .iter()
                            .map(|&t| (self.ast.ty(t).span, self.print_type(t)))
                            .collect();
                        parts.push(self.print_delimited_list(
                            "(",
                            ")",
                            items,
                            name.span.end,
                            next_limit,
                            false,
                        ));
                    }
                }
                self.arena.concat(&parts)
            }
            Variant::Spread(t) => {
                let dots = self.arena.text("..");
                let td = self.print_type(*t);
                self.arena.concat(&[dots, td])
            }
        }
    }

    fn print_effect(
        &mut self,
        vis: DocId,
        name: &crate::syntax::Name,
        generics: &[GenericParam],
        operations: &[StmtId],
        spreads: &[TypeId],
        stmt_span: Span,
    ) -> DocId {
        let mut parts = vec![
            vis,
            self.arena.text("eff "),
            self.arena.owned(name.value.clone()),
        ];
        if !generics.is_empty() {
            parts.push(self.print_generic_params(generics, name.span.end, stmt_span.end));
        }

        // Merge operations and spreads in exact source order.
        enum EffMember {
            Op(StmtId, Span),
            Spread(TypeId, Span),
        }
        let mut members: Vec<EffMember> = Vec::with_capacity(operations.len() + spreads.len());
        for &op in operations {
            members.push(EffMember::Op(op, self.ast.stmt(op).span));
        }
        for &sp in spreads {
            members.push(EffMember::Spread(sp, self.ast.ty(sp).span));
        }
        members.sort_by_key(|m| match m {
            EffMember::Op(_, s) | EffMember::Spread(_, s) => s.start,
        });

        let open_pos = self
            .tokens
            .find_bracket_span(name.span.end, stmt_span.end, "{");
        let close_byte = open_pos.map_or(stmt_span.end, |(_, c)| c);
        parts.push(self.print_braced_items(
            name.span.end,
            close_byte,
            &members,
            |_, m| match m {
                EffMember::Op(_, s) | EffMember::Spread(_, s) => *s,
            },
            |this, member, _| match member {
                EffMember::Op(stmt_id, _) => {
                    let s = this.ast.stmt(*stmt_id);
                    let mut op_parts = Vec::new();
                    if !s.value.attrs.is_empty() {
                        op_parts.push(this.print_meta_attrs(
                            s.span.start,
                            s.span.end,
                            &s.value.attrs,
                        ));
                        op_parts.push(this.arena.hard_line());
                    }
                    if let StmtKind::Function(fun) = &s.value.kind {
                        let empty = this.arena.empty();
                        op_parts.push(this.print_function(empty, fun, s.span, true));
                    }
                    this.arena.concat(&op_parts)
                }
                EffMember::Spread(ty_id, _) => {
                    let dots = this.arena.text("..");
                    let td = this.print_type(*ty_id);
                    this.arena.concat(&[dots, td])
                }
            },
        ));
        self.arena.concat(&parts)
    }

    fn print_sub(
        &mut self,
        vis: DocId,
        name: &crate::syntax::Name,
        items: &[StmtId],
        stmt_span: Span,
    ) -> DocId {
        let mut parts = vec![
            vis,
            self.arena.text("sub "),
            self.arena.owned(name.value.clone()),
        ];
        let close_byte = self
            .tokens
            .find_bracket_span(name.span.end, stmt_span.end, "{")
            .map_or(stmt_span.end, |(_, c)| c);
        if items.is_empty() && !self.comments.has_comment_in(name.span.end, close_byte) {
            parts.push(self.arena.text(" {}"));
            return self.arena.concat(&parts);
        }
        parts.push(self.arena.text(" {"));
        let hl = self.arena.hard_line();
        let body = self.print_stmt_list(items, name.span.end, close_byte, true);
        let (dangling, had_d) =
            self.comments
                .emit_dangling(&mut self.arena, close_byte, !items.is_empty());
        let inner = if had_d {
            self.arena.concat(&[hl, body, dangling])
        } else {
            self.arena.concat(&[hl, body])
        };
        parts.push(self.arena.indent(inner));
        parts.push(self.arena.hard_line());
        parts.push(self.arena.text("}"));
        self.arena.concat(&parts)
    }

    fn print_import(&mut self, vis: DocId, import: &Import, stmt_span: Span) -> DocId {
        let mut parts = vec![vis, self.arena.text("use ")];
        let mut has_prefix = false;
        if let Some(file) = &import.file {
            for (i, seg) in file.iter().enumerate() {
                if i > 0 {
                    parts.push(self.arena.text("/"));
                }
                parts.push(self.arena.owned(seg.value.clone()));
            }
            has_prefix = true;
        }
        for seg in &import.modules {
            if has_prefix {
                parts.push(self.arena.text("::"));
            }
            parts.push(self.arena.owned(seg.value.clone()));
            has_prefix = true;
        }
        match &import.target {
            ImportTarget::Module(alias) => {
                if let Some(a) = alias {
                    parts.push(self.arena.text(" as "));
                    parts.push(self.arena.owned(a.value.clone()));
                }
            }
            ImportTarget::Glob => {
                parts.push(self.arena.text("::*"));
            }
            ImportTarget::Items(items) => {
                parts.push(self.arena.text("::"));
                if items.len() == 1
                    && !self.tokens.import_list_is_parenthesized(stmt_span)
                    && let Some((name, alias)) = items.first()
                {
                    parts.push(self.arena.owned(name.value.clone()));
                    if let Some(a) = alias {
                        parts.push(self.arena.text(" as "));
                        parts.push(self.arena.owned(a.value.clone()));
                    }
                } else {
                    let docs: Vec<(Span, DocId)> = items
                        .iter()
                        .map(|(name, alias)| {
                            let mut p = vec![self.arena.owned(name.value.clone())];
                            if let Some(a) = alias {
                                p.push(self.arena.text(" as "));
                                p.push(self.arena.owned(a.value.clone()));
                            }
                            (name.span, self.arena.concat(&p))
                        })
                        .collect();
                    parts.push(self.print_delimited_list(
                        "(",
                        ")",
                        docs,
                        stmt_span.start,
                        stmt_span.end,
                        false,
                    ));
                }
            }
        }
        self.arena.concat(&parts)
    }

    fn print_binding(&mut self, vis: DocId, binding: &crate::syntax::Binding) -> DocId {
        let mut parts = vec![vis];
        if binding.is_meta {
            parts.push(self.arena.text("meta "));
        }
        if binding.storage.variable {
            parts.push(self.arena.text("var "));
        } else {
            parts.push(self.arena.text("let "));
        }
        if let Some(m) = binding.storage.mode.as_str() {
            parts.push(self.arena.text(m));
            parts.push(self.arena.text(" "));
        }
        parts.push(self.print_pattern(binding.pattern));
        if let Some(ty_id) = binding.ty {
            if matches!(self.ast.ty(ty_id).value, Type::Refined(None, _)) {
                parts.push(self.arena.text(" "));
            } else {
                parts.push(self.arena.text(": "));
            }
            parts.push(self.print_type(ty_id));
        }
        for guard in &binding.guards {
            parts.push(self.arena.text(" |> "));
            parts.push(self.print_path(guard));
        }
        if let Some(val_id) = binding.value {
            parts.push(self.arena.text(" = "));
            parts.push(self.print_expr(val_id));
        }
        if let Some(fb_id) = binding.fallback {
            parts.push(self.arena.text(" else "));
            parts.push(self.print_block(fb_id, false));
        }
        self.arena.concat(&parts)
    }

    pub(super) fn print_handler(&mut self, handler: &Handler) -> DocId {
        let mut parts = Vec::new();
        if handler.is_ctl {
            parts.push(self.arena.text("ctl "));
        }
        parts.push(self.print_path(&handler.operation));
        parts.push(self.arena.text(" = "));
        if let Some(m) = handler.mode.as_str() {
            parts.push(self.arena.text(m));
            parts.push(self.arena.text(" "));
        }
        parts.push(self.print_expr(handler.value));
        self.arena.concat(&parts)
    }

    pub(super) fn print_storage(&mut self, storage: &Storage, trailing_space: bool) -> DocId {
        let mut parts = Vec::new();
        if storage.bind_slot {
            parts.push(self.arena.text("let "));
            if let Some(path) = &storage.slot_path {
                parts.push(self.print_path(path));
            } else {
                parts.push(self.arena.text("_"));
            }
        }
        if storage.bind_mode {
            if !parts.is_empty() {
                parts.push(self.arena.text(" "));
            }
            parts.push(self.arena.text("let "));
            if let Some(path) = &storage.mode_path {
                parts.push(self.print_path(path));
            } else {
                parts.push(self.arena.text("_"));
            }
        } else {
            if storage.variable {
                parts.push(self.arena.text("var"));
            }
            if let Some(path) = &storage.slot_path {
                if !parts.is_empty() {
                    parts.push(self.arena.text(" "));
                }
                parts.push(self.print_path(path));
            }
            if let Some(expr) = storage.slot_expr {
                if !parts.is_empty() {
                    parts.push(self.arena.text(" "));
                }
                parts.push(self.print_expr(expr));
            }
            if let Some(m) = storage.mode.as_str() {
                if !parts.is_empty() {
                    parts.push(self.arena.text(" "));
                }
                parts.push(self.arena.text(m));
            }
            if let Some(path) = &storage.mode_path {
                if !parts.is_empty() {
                    parts.push(self.arena.text(" "));
                }
                parts.push(self.print_path(path));
            }
            if let Some(expr) = storage.access_expr {
                if !parts.is_empty() {
                    parts.push(self.arena.text(" "));
                }
                parts.push(self.print_expr(expr));
            }
        }
        if parts.is_empty() {
            return self.arena.empty();
        }
        if trailing_space {
            parts.push(self.arena.text(" "));
        }
        self.arena.concat(&parts)
    }
}
