use lang_source::{diag::Code, span::Span};

use crate::{
    lexer::{ContextualTypeModifier, IdentKind, Kind, Kw, Word, contextual_type_modifier_at},
    syntax::{
        ExprId, Function, Handler, Import, ImportTarget, LoopSpec, Mode, Obligations, Parameter,
        Signature, StateClause, StateKind, Stmt, StmtId, StmtKind, Storage, TypeDecl,
        TypeDefinition, TypeKind, Variant, Visibility, WhereProof,
    },
};

use super::{Angle, FileKind, Layout, Parser, Result, expr::ARGUMENT};

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Context {
    Module,
    Sub,
    Snippet,
    Block,
    BlockWhere,
    SignatureWhere,
    LoopWhere,
}

const PARAMETERS: &[Mode] = &[Mode::Mut, Mode::Ref, Mode::Shared, Mode::New, Mode::Via];

impl Parser<'_> {
    pub(super) fn sequence(
        &mut self,
        close: Option<&str>,
        context: Context,
    ) -> Result<Vec<StmtId>> {
        let mut items = Vec::new();
        let mut saw_module_decl = false;
        self.separators();
        while self.current().kind != Kind::Eof
            && !close.is_some_and(|close| self.is(close))
            && !(context == Context::Block && self.is("where"))
        {
            let before = self.pos;
            let start = self.current().span;
            let delimiter_depth = self.delimiters.len();
            match self.nested(|p| p.statement(context)) {
                Ok(stmt) => {
                    if matches!(context, Context::Module | Context::Sub | Context::Snippet) {
                        match &self.ast.stmt(stmt).value.kind {
                            StmtKind::Import(_) => {}
                            StmtKind::ModuleForbids(_) => {
                                if saw_module_decl {
                                    let diag = self.error(
                                        Code::E0120,
                                        start,
                                        "'use @no(...)' must appear before module or sub declarations",
                                    );
                                    if !self.recover {
                                        return Err(diag);
                                    }
                                    self.diagnostics.push(diag);
                                }
                            }
                            StmtKind::Error => {}
                            _ => {
                                saw_module_decl = true;
                            }
                        }
                    }
                    items.push(stmt);
                    if !self.separators()
                        && self.current().kind != Kind::Eof
                        && !close.is_some_and(|close| self.is(close))
                    {
                        let diag = self.unexpected("expected a newline or semicolon");
                        if !self.recover || matches!(diag.code, Some(Code::E0122 | Code::E0123)) {
                            return Err(diag);
                        }
                        self.diagnostics.push(diag);
                        self.sync_statement(close, context);
                    }
                }
                Err(diag) => {
                    if !self.recover || matches!(diag.code, Some(Code::E0122 | Code::E0123)) {
                        return Err(diag);
                    }
                    self.delimiters.truncate(delimiter_depth);
                    self.diagnostics.push(diag);
                    let err_stmt = self.ast.add_stmt(
                        start.join(self.last),
                        Stmt {
                            attrs: Vec::new(),
                            visibility: Visibility::Private,
                            kind: StmtKind::Error,
                        },
                    );
                    items.push(err_stmt);
                    if self.pos == before {
                        self.bump();
                    }
                    self.sync_statement(close, context);
                }
            }
        }
        Ok(items)
    }

    fn sync_statement(&mut self, close: Option<&str>, context: Context) {
        let mut brace_depth = 0usize;
        while self.current().kind != Kind::Eof {
            if brace_depth == 0 {
                if self.current().kind == Kind::Newline || self.is(";") {
                    self.separators();
                    return;
                }
                if close.is_some_and(|c| self.is(c))
                    || (context == Context::Block && self.is("where"))
                {
                    return;
                }
            }
            match self.text() {
                "{" | ".{" => brace_depth += 1,
                "}" => {
                    if brace_depth == 0 {
                        return;
                    }
                    brace_depth -= 1;
                }
                _ => {}
            }
            self.bump();
        }
    }

    fn statement(&mut self, context: Context) -> Result<StmtId> {
        let start = self.current().span;
        let attrs = if matches!(context, Context::Block | Context::Snippet) {
            self.tight_attributes()?
        } else {
            self.attributes()?
        };
        let visibility = if self.eat("pub") {
            Visibility::Public
        } else if self.eat("pkg") {
            Visibility::Package
        } else {
            Visibility::Private
        };
        let top = matches!(context, Context::Module | Context::Sub);
        if matches!(
            context,
            Context::Block | Context::BlockWhere | Context::SignatureWhere | Context::LoopWhere
        ) && visibility != Visibility::Private
        {
            return Err(self.error(
                Code::E0120,
                start,
                "visibility modifier is not allowed in local scope",
            ));
        }
        if context == Context::Module
            && self.kind == FileKind::Executable
            && visibility != Visibility::Private
        {
            return Err(self.error(
                Code::E0905,
                start,
                "executable root declarations are private",
            ));
        }
        let meta = self.is("meta") && matches!(self.next_text(), "let" | "fn");
        if meta {
            if self.next_text() == "let"
                && self
                    .tokens
                    .get(self.pos + 2)
                    .is_some_and(|t| t.kind == Kind::Keyword(Kw::Type))
            {
                return Err(self.error(
                    Code::E0120,
                    start,
                    "meta modifier cannot be applied to a let type declaration",
                ));
            }
            self.bump();
        }
        let combined_let_linear = self
            .tokens
            .get(self.pos + 2)
            .is_some_and(|t| t.kind == Kind::Keyword(Kw::Type))
            && ((self.current().kind == Kind::Keyword(Kw::Let) && self.next_text() == "linear")
                || (self.text() == "linear"
                    && self
                        .tokens
                        .get(self.pos + 1)
                        .is_some_and(|t| t.kind == Kind::Keyword(Kw::Let))));
        if combined_let_linear {
            return Err(self.error(
                Code::E0120,
                start,
                "cannot combine 'let' and 'linear' on a type declaration",
            ));
        }
        let type_modifier = contextual_type_modifier_at(self.tokens, self.file.text(), self.pos);
        let is_linear_type = type_modifier == Some(ContextualTypeModifier::Linear);
        let is_let_type = type_modifier == Some(ContextualTypeModifier::Let);
        let is_type_decl = self.is("type") || is_linear_type || is_let_type;
        let declaration = matches!(self.text(), "fn" | "eff" | "sub") || is_type_decl;
        if context == Context::Block && declaration {
            return Err(self.error(
                Code::E0703,
                start,
                "local declaration belongs in a trailing where clause",
            ));
        }
        if context == Context::BlockWhere && (!declaration || self.is("sub")) {
            return Err(self.error(
                Code::E0702,
                start,
                "invalid declaration in block where clause",
            ));
        }
        if context == Context::SignatureWhere
            && (!declaration || matches!(self.text(), "sub" | "eff"))
        {
            return Err(self.error(
                Code::E0704,
                start,
                "invalid declaration in signature where clause",
            ));
        }
        if context == Context::LoopWhere && !is_type_decl {
            return Err(self.error(
                Code::E0704,
                start,
                "loop where clause only admits static invariants and local type declarations",
            ));
        }
        let kind = match self.text() {
            "fn" => {
                if self.next_text() == "main"
                    && (meta
                        || context == Context::Sub
                        || context == Context::Module && self.kind != FileKind::Executable)
                {
                    return Err(self.error(
                        Code::E0904,
                        start,
                        "main must be an ordinary function in the executable root",
                    ));
                }
                StmtKind::Function(Box::new(self.function(meta, false)?))
            }
            "type" => StmtKind::Type(Box::new(self.type_decl(false, false)?)),
            "linear" if is_linear_type => {
                self.bump();
                StmtKind::Type(Box::new(self.type_decl(true, false)?))
            }
            "let" if is_let_type => {
                self.bump();
                StmtKind::Type(Box::new(self.type_decl(false, true)?))
            }
            "sub" => {
                self.bump();
                let name = self.name(Some(Word::Pascal), false)?;
                self.open("{", "}", Layout::Block)?;
                let items = self.sequence(Some("}"), Context::Sub)?;
                self.close("}")?;
                StmtKind::Sub { name, items }
            }
            "eff" => self.effect()?,
            "use" => {
                let next_kind = self.tokens.get(self.pos + 1).map(|t| t.kind);
                if matches!(next_kind, Some(Kind::At))
                    && self.peek_token(2).is_some_and(|t| {
                        t.tight_left
                            && t.kind == Kind::Ident(IdentKind::Value)
                            && t.text(self.file) == "no"
                    })
                {
                    if !matches!(context, Context::Module | Context::Sub | Context::Snippet) {
                        return Err(self.error(
                            Code::E0120,
                            start,
                            "'use @no(...)' is only allowed at module or sub top level",
                        ));
                    }
                    if visibility != Visibility::Private || meta {
                        return Err(self.error(
                            Code::E0120,
                            start,
                            "visibility and meta modifiers cannot be applied to 'use @no(...)'",
                        ));
                    }
                    self.bump(); // consume `use`
                    let mut forbids = Vec::new();
                    loop {
                        let at_span = self.bump().span;
                        self.parse_no_clause(at_span, &mut forbids)?;
                        if self.is("@")
                            && self.peek_token(1).is_some_and(|t| {
                                t.tight_left
                                    && t.kind == Kind::Ident(IdentKind::Value)
                                    && t.text(self.file) == "no"
                            })
                        {
                            continue;
                        }
                        break;
                    }
                    StmtKind::ModuleForbids(forbids)
                } else if matches!(
                    next_kind,
                    Some(Kind::StringStart | Kind::RawString | Kind::Bytes | Kind::RawBytes)
                ) {
                    if !matches!(context, Context::Module | Context::Sub | Context::Snippet) {
                        return Err(self.error(
                            Code::E0120,
                            start,
                            "declarative resource embedding is only allowed at module or sub level",
                        ));
                    }
                    StmtKind::Resource(self.resource_decl()?)
                } else if self.is_foreign_use_block() {
                    if meta {
                        return Err(self.error(
                            Code::E0120,
                            start,
                            "meta modifier cannot be applied to a foreign 'use' block",
                        ));
                    }
                    if !matches!(context, Context::Module | Context::Sub | Context::Snippet) {
                        return Err(self.error(
                            Code::E0120,
                            start,
                            "foreign 'use' declaration is only allowed at module or sub top level",
                        ));
                    }
                    self.decl_block()?
                } else {
                    StmtKind::Import(self.import()?)
                }
            }
            "let" | "var" => self.binding(meta, top)?,
            "defer" if !top => {
                self.bump();
                let guard = if self.tight("(") {
                    let lparen = self.open("(", ")", Layout::List)?;
                    self.skip_lines();
                    if self.is(")") {
                        return Err(self.error(
                            Code::E0120,
                            lparen,
                            "'defer(...)' requires a linear binding name",
                        ));
                    }
                    let name = self.name(Some(Word::Value), false)?;
                    self.skip_lines();
                    if self.is(",") {
                        return Err(self.error(
                            Code::E0120,
                            self.current().span,
                            "'defer(...)' guards a single linear binding; write separate 'defer(a)' and 'defer(b)' statements",
                        ));
                    }
                    self.close(")")?;
                    Some(name)
                } else {
                    None
                };
                let body = if self.is("{") {
                    self.block()?
                } else {
                    self.expr()?
                };
                StmtKind::Defer { guard, body }
            }
            "with" if !top => {
                self.bump();
                let mut look = self.lookahead();
                look.skip_newlines();
                if look.kind() == Some(Kind::LBrace) {
                    self.skip_lines();
                    self.open("{", "}", Layout::Block)?;
                    self.separators();
                    let mut handlers = Vec::new();
                    while !self.is("}") {
                        if !self.is_handler_arm() {
                            return Err(self.unexpected("expected a handler arm in 'with { ... }'"));
                        }
                        handlers.push(self.handler()?);
                        if !self.separators() {
                            break;
                        }
                    }
                    if handlers.is_empty() {
                        return Err(
                            self.unexpected("expected at least one handler arm in 'with { ... }'")
                        );
                    }
                    self.close("}")?;
                    StmtKind::With(handlers)
                } else if self.is_handler_arm() {
                    StmtKind::With(vec![self.handler()?])
                } else {
                    let expr = self.expression(
                        2,
                        super::expr::ExprContext {
                            stop_at_as: true,
                            ..super::expr::ExprContext::default()
                        },
                    )?;
                    let mut params = Vec::new();
                    self.continue_lines(|rest| {
                        rest.first()
                            .is_some_and(|t| t.kind == Kind::Keyword(Kw::As))
                    });
                    if self.eat("as") {
                        self.skip_lines();
                        loop {
                            let param = self.parameter(false, false)?;
                            if param.is_meta {
                                return Err(self.error(
                                    Code::E0120,
                                    param.name.as_ref().map_or(self.last, |n| n.span),
                                    "'meta' is not allowed on 'with ... as' parameters",
                                ));
                            }
                            if param.default.is_some() {
                                return Err(self.error(
                                    Code::E0120,
                                    self.last,
                                    "default values are not allowed on 'with ... as' parameters",
                                ));
                            }
                            params.push(param);
                            if !self.eat(",") {
                                break;
                            }
                            self.skip_lines();
                        }
                    }
                    StmtKind::WithExpr {
                        expr,
                        params,
                        desugared: expr,
                    }
                }
            }
            _ if !top && visibility == Visibility::Private && attrs.is_empty() => {
                StmtKind::Expr(self.expr()?)
            }
            _ => return Err(self.unexpected("expected a declaration")),
        };
        if !attrs.is_empty()
            && (matches!(
                kind,
                StmtKind::Binding(_)
                    | StmtKind::Import(_)
                    | StmtKind::ModuleForbids(_)
                    | StmtKind::Resource(_)
                    | StmtKind::ForeignUse { .. }
                    | StmtKind::Defer { .. }
                    | StmtKind::EffectAlias { .. }
            ) || matches!(&kind, StmtKind::Type(decl) if decl.kind == TypeKind::Alias && !matches!(decl.definition, TypeDefinition::Sum(_))))
        {
            return Err(self.error(
                Code::E0708,
                start,
                "metadata is prohibited on this declaration",
            ));
        }
        Ok(self.ast.add_stmt(
            start.join(self.last),
            Stmt {
                visibility,
                attrs,
                kind,
            },
        ))
    }

    pub(super) fn meta_paren_followed_by_brace(&self, lparen_pos: usize) -> bool {
        let mut look = super::Lookahead::new(self.tokens, lparen_pos);
        if look.kind() != Some(Kind::LParen) {
            return false;
        }
        let mut depth = 0usize;
        while let Some(tok) = look.current() {
            match tok.kind {
                Kind::LParen => depth += 1,
                Kind::RParen => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        look.advance();
                        look.skip_newlines();
                        return look.kind() == Some(Kind::LBrace);
                    }
                }
                Kind::Eof => return false,
                _ => {}
            }
            look.advance();
        }
        false
    }

    fn tight_attributes(&mut self) -> Result<Vec<ExprId>> {
        let mut attrs = Vec::new();
        while self.is("meta")
            && self
                .tokens
                .get(self.pos + 1)
                .is_some_and(|tok| tok.tight_left && tok.text(self.file) == "(")
            && !self.meta_paren_followed_by_brace(self.pos + 1)
        {
            self.bump();
            self.open("(", ")", Layout::List)?;
            attrs.extend(self.list(")", Self::expr)?);
            self.skip_lines();
        }
        Ok(attrs)
    }

    pub(super) fn attributes(&mut self) -> Result<Vec<ExprId>> {
        let mut attrs = Vec::new();
        while self.is("meta") && self.next_text() == "(" {
            self.bump();
            if !self.tight("(") {
                return Err(self.unexpected("metadata requires tightly attached parentheses"));
            }
            self.open("(", ")", Layout::List)?;
            attrs.extend(self.list(")", Self::expr)?);
            self.skip_lines();
        }
        Ok(attrs)
    }

    fn function(&mut self, meta: bool, operation: bool) -> Result<Function> {
        self.require("fn")?;
        let name = self.name(Some(Word::Value), false)?;
        let generics = self.generics()?;
        let mut signature = self.signature(true, operation)?;
        if operation {
            let mut keep_effects = Vec::with_capacity(signature.obligations.effects.len());
            let mut keep_spans = Vec::with_capacity(signature.obligations.effect_spans.len());
            let effects = std::mem::take(&mut signature.obligations.effects);
            let spans = std::mem::take(&mut signature.obligations.effect_spans);
            for (idx, path) in effects.into_iter().enumerate() {
                let eff_span = spans.get(idx).copied().unwrap_or(path.span);
                let is_bare_ctl = matches!(
                    path.segments.as_slice(),
                    [seg] if seg.arguments.is_empty() && seg.name.value == "ctl"
                );
                if is_bare_ctl {
                    if signature.is_ctl {
                        return Err(self.error(
                            Code::E0120,
                            eff_span,
                            "duplicate '@ctl' on effect operation",
                        ));
                    }
                    signature.is_ctl = true;
                    signature.ctl_span = Some(eff_span);
                } else {
                    keep_effects.push(path);
                    keep_spans.push(eff_span);
                }
            }
            signature.obligations.effects = keep_effects;
            signature.obligations.effect_spans = keep_spans;
        }
        self.continue_lines(|rest| {
            matches!(
                rest.first().map(|t| t.kind),
                Some(Kind::Keyword(Kw::Where) | Kind::LBrace)
            )
        });
        let (helpers, where_proofs) = if self.eat("where") {
            self.signature_where(operation)?
        } else {
            (Vec::new(), Vec::new())
        };
        signature.where_proofs.extend(where_proofs);
        let body = if self.is("{") && !operation {
            let block = self.block()?;
            if !meta
                && self.kind == FileKind::Interface
                && matches!(
                    &self.ast.expr(block).value,
                    crate::syntax::Expr::Block {
                        statements,
                        helpers
                    } if statements.is_empty() && helpers.is_empty()
                )
            {
                None
            } else {
                Some(block)
            }
        } else {
            None
        };
        Ok(Function {
            name,
            is_meta: meta,
            generics,
            signature,
            helpers,
            body,
        })
    }

    pub(super) fn loop_spec(&mut self) -> Result<LoopSpec> {
        let mut spec = LoopSpec::default();
        while matches!(self.current().kind, Kind::Ident(IdentKind::Pascal)) {
            let start = self.current().span;
            let path = self.path(Angle::Type, false)?;
            let span = start.join(path.span);
            spec.invariants.push(WhereProof {
                kind: crate::syntax::WhereProofKind::Entry(crate::syntax::RefinementPred::Named(
                    path,
                )),
                span,
            });
        }
        self.continue_lines(|rest| {
            matches!(
                rest.first().map(|t| t.kind),
                Some(Kind::Keyword(Kw::Where) | Kind::LBrace)
            )
        });
        if self.eat("where") {
            if self.is("{") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "'where' clauses do not use '{ ... }'",
                ));
            }
            self.separators();
            while self.current().kind != Kind::Eof && !self.is("{") {
                if self.is("recur") {
                    let start = self.current().span;
                    let measures = self.recur_measure()?;
                    let span = start.join(self.last);
                    spec.invariants.push(WhereProof {
                        kind: crate::syntax::WhereProofKind::Recur(measures),
                        span,
                    });
                    if !self.separators() && !self.is("{") {
                        return Err(self.unexpected("expected a newline or semicolon"));
                    }
                } else if self.is("->") {
                    return Err(self.error(
                        Code::E0120,
                        self.current().span,
                        "loop where clauses use invariants without '->'",
                    ));
                } else if self.is_where_proof_start() {
                    let start = self.current().span;
                    let pred = self.refinement_pred()?;
                    let span = start.join(self.last);
                    spec.invariants.push(WhereProof {
                        kind: crate::syntax::WhereProofKind::Entry(pred),
                        span,
                    });
                    if !self.separators() && !self.is("{") {
                        return Err(self.unexpected("expected a newline or semicolon"));
                    }
                } else {
                    let stmt = self.nested(|p| p.statement(Context::LoopWhere))?;
                    spec.helpers.push(stmt);
                    if !self.separators() && !self.is("{") {
                        return Err(self.unexpected("expected a newline or semicolon"));
                    }
                }
            }
        }
        self.skip_lines();
        Ok(spec)
    }

    fn recur_measure(&mut self) -> Result<Vec<ExprId>> {
        self.require("recur")?;
        if !self.tight("(") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "termination measure requires tight 'recur(...)'",
            ));
        }
        self.open("(", ")", Layout::List)?;
        let measures = self.list(")", Self::type_static_expr)?;
        if measures.is_empty() {
            return Err(self.error(
                Code::E0120,
                self.last,
                "'recur(...)' termination measure requires at least one integer expression",
            ));
        }
        Ok(measures)
    }

    fn is_where_proof_start(&self) -> bool {
        if self.is("->")
            || self.is("recur")
            || self.is("\\")
            || self.is("(")
            || self.is("-")
            || self.is("!")
            || self.is("~")
            || self.is("<")
        {
            return true;
        }
        if self.is("in")
            && self
                .peek_token(1)
                .is_some_and(|t| t.kind == Kind::LParen && t.tight_left)
        {
            return true;
        }
        match self.current().kind {
            Kind::Int
            | Kind::Char
            | Kind::Float
            | Kind::Bool
            | Kind::StringStart
            | Kind::RawString
            | Kind::Bytes
            | Kind::RawBytes
            | Kind::Ident(IdentKind::Pascal | IdentKind::Constant) => true,
            Kind::Ident(IdentKind::Value) => {
                if contextual_type_modifier_at(self.tokens, self.file.text(), self.pos).is_some() {
                    return false;
                }
                if self.text() == "linear"
                    && self
                        .peek_token(1)
                        .is_some_and(|t| t.kind == Kind::Keyword(Kw::Let))
                    && self
                        .peek_token(2)
                        .is_some_and(|t| t.kind == Kind::Keyword(Kw::Type))
                {
                    return false;
                }
                true
            }
            _ => false,
        }
    }

    fn signature_where(&mut self, operation: bool) -> Result<(Vec<StmtId>, Vec<WhereProof>)> {
        let mut helpers = Vec::new();
        let mut proofs = Vec::new();
        self.separators();
        while self.current().kind != Kind::Eof && !self.is("{") {
            let is_proof = self.is_where_proof_start();
            if operation && !is_proof {
                break;
            }
            if !is_proof
                && helpers.is_empty()
                && !proofs.is_empty()
                && matches!(self.text(), "pub" | "pkg" | "}")
            {
                break;
            }
            if is_proof {
                let start = self.current().span;
                let kind = if self.is("recur") {
                    if operation {
                        return Err(self.error(
                            Code::E0120,
                            start,
                            "'where recur(...)' is not allowed on effect operations",
                        ));
                    }
                    crate::syntax::WhereProofKind::Recur(self.recur_measure()?)
                } else {
                    let is_exit = self.eat("->");
                    if is_exit {
                        self.skip_lines();
                        if self.is("recur") {
                            return Err(self.error(
                                Code::E0120,
                                self.current().span,
                                "'recur(...)' is a termination measure, not an exit postcondition; write 'where recur(...)' without '->'",
                            ));
                        }
                    }
                    let pred = self.refinement_pred()?;
                    if is_exit {
                        crate::syntax::WhereProofKind::Exit(pred)
                    } else {
                        crate::syntax::WhereProofKind::Entry(pred)
                    }
                };
                let span = start.join(self.last);
                proofs.push(WhereProof { kind, span });
                let before_sep = self.pos;
                let had_sep = self.separators();
                let next_is_proof = self.is_where_proof_start();
                let stops_bodyless = if operation {
                    !next_is_proof
                } else {
                    helpers.is_empty() && matches!(self.text(), "pub" | "pkg" | "}")
                        || self.current().kind == Kind::Eof
                };
                if stops_bodyless {
                    if had_sep {
                        self.pos = before_sep;
                    }
                    break;
                }
                if !had_sep && !self.is("{") && !self.is("}") {
                    return Err(self.unexpected("expected a newline or semicolon"));
                }
            } else {
                let before = self.pos;
                let start = self.current().span;
                let delimiter_depth = self.delimiters.len();
                match self.nested(|p| p.statement(Context::SignatureWhere)) {
                    Ok(stmt) => {
                        helpers.push(stmt);
                        if !self.separators() && self.current().kind != Kind::Eof && !self.is("{") {
                            let diag = self.unexpected("expected a newline or semicolon");
                            if !self.recover || matches!(diag.code, Some(Code::E0122 | Code::E0123))
                            {
                                return Err(diag);
                            }
                            self.diagnostics.push(diag);
                            self.sync_statement(Some("{"), Context::SignatureWhere);
                        }
                    }
                    Err(diag) => {
                        if !self.recover || matches!(diag.code, Some(Code::E0122 | Code::E0123)) {
                            return Err(diag);
                        }
                        self.delimiters.truncate(delimiter_depth);
                        self.diagnostics.push(diag);
                        let err_stmt = self.ast.add_stmt(
                            start.join(self.last),
                            Stmt {
                                attrs: Vec::new(),
                                visibility: Visibility::Private,
                                kind: StmtKind::Error,
                            },
                        );
                        helpers.push(err_stmt);
                        if self.pos == before {
                            self.bump();
                        }
                        self.sync_statement(Some("{"), Context::SignatureWhere);
                    }
                }
            }
        }
        Ok((helpers, proofs))
    }

    pub(super) fn signature(&mut self, named: bool, parameter_types: bool) -> Result<Signature> {
        self.signature_with_method_up(named, parameter_types, false)
    }

    pub(super) fn signature_with_method_up(
        &mut self,
        named: bool,
        parameter_types: bool,
        allow_method_up: bool,
    ) -> Result<Signature> {
        self.open("(", ")", Layout::List)?;
        let params = self.list(")", |p| p.parameter(named, parameter_types))?;
        let params_close_span = self.last;
        let obligations = self.obligations_inner(allow_method_up)?;
        self.continue_lines(|rest| rest.first().is_some_and(|t| t.kind == Kind::Arrow));
        let arrow_span = self.require("->")?.span;
        self.skip_lines();
        let (result_mode, result_mode_start) =
            self.mode_spanned(&[Mode::New, Mode::Ref, Mode::Shared, Mode::Infer]);
        let mut result_sources = Vec::new();
        if matches!(result_mode, Mode::Ref | Mode::Shared) {
            self.open("(", ")", Layout::List)?;
            loop {
                self.skip_lines();
                result_sources.push(self.name(Some(Word::Value), false)?);
                self.skip_lines();
                if !self.eat("|") {
                    break;
                }
            }
            self.close(")")?;
        }
        let result_mode_span = result_mode_start.map(|start| start.join(self.last));
        if self.text() == "|>" {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "return type requires a base type before '|>' (write '-> U32' for ranges or '-> T |> Pred' for predicates)",
            ));
        }
        let base = self.type_union(false)?;
        let (result, guards) = self.parse_guarded_type_slot(Some(base))?;
        let where_proofs = Vec::new();
        Ok(Signature {
            is_ctl: false,
            ctl_span: None,
            params,
            params_close_span,
            obligations,
            arrow_span,
            result_mode,
            result_mode_span,
            result_sources,
            result,
            guards,
            where_proofs,
        })
    }

    pub(super) fn parameter(&mut self, named: bool, types_only: bool) -> Result<Parameter> {
        self.layout();
        let meta = !types_only && self.eat("meta");
        let (mode, mode_span) = self.mode_spanned(PARAMETERS);
        if self.eat("var") {
            return Err(self.error(Code::E0403, self.last, "parameters cannot be reassignable"));
        }
        let pattern = if !named && !types_only && !meta {
            Some(self.pattern(false)?)
        } else {
            None
        };
        let name = if let Some(pattern) = pattern {
            match &self.ast.pattern(pattern).value {
                crate::syntax::Pattern::Binding(_, name) => Some(name.clone()),
                _ => None,
            }
        } else if !types_only
            || self.next_text() == ":"
            || (matches!(
                self.current().kind,
                Kind::Ident(IdentKind::Value | IdentKind::Wildcard)
            ) && self.next_text() == "|>")
        {
            Some(self.name(Some(Word::Value), true)?)
        } else {
            None
        };
        let (ty, guards) = if (types_only && name.is_none() && !self.is("|>")) || self.eat(":") {
            let base = self.type_union(false)?;
            self.parse_guarded_type_slot(Some(base))?
        } else if self.is("|>") {
            self.parse_guarded_type_slot(None)?
        } else if named
            && matches!(
                self.current().kind,
                Kind::Primitive(_) | Kind::Ident(IdentKind::Pascal)
            )
        {
            self.require(":")?;
            self.parse_guarded_type_slot(None)?
        } else {
            self.parse_guarded_type_slot(None)?
        };
        let default = if !types_only && self.eat("=") {
            Some(self.expr()?)
        } else {
            None
        };
        Ok(Parameter {
            name,
            pattern,
            is_meta: meta,
            mode,
            mode_span,
            ty,
            guards,
            default,
        })
    }

    pub(super) fn obligations(&mut self) -> Result<Obligations> {
        self.obligations_inner(false)
    }

    fn obligations_inner(&mut self, allow_method_up: bool) -> Result<Obligations> {
        let mut obligations = Obligations::default();
        loop {
            self.continue_lines(|rest| {
                matches!(rest.first().map(|t| t.kind), Some(Kind::At | Kind::Amp))
            });
            if self.eat("@") {
                let at_span = self.last;
                if self.text() == "fn" && self.current().tight_left {
                    return Err(self.error(
                        Code::E0120,
                        at_span.join(self.current().span),
                        "unexpected keyword 'fn' after '@'; use '@ @no(ctl)' for direct-only open effects",
                    ));
                }
                if self.text() == "no"
                    && self.current().tight_left
                    && self.current().kind == Kind::Ident(IdentKind::Value)
                {
                    self.parse_no_clause(at_span, &mut obligations.forbids)?;
                    continue;
                }
                if self.is("(") && self.current().tight_left {
                    self.open("(", ")", Layout::List)?;
                    self.close(")")?;
                    continue;
                }
                let effect = matches!(
                    self.current().kind,
                    Kind::Ident(IdentKind::Value | IdentKind::Pascal | IdentKind::Constant)
                        | Kind::Primitive(_)
                );
                if effect && self.current().tight_left {
                    let path = self.path(Angle::Type, true)?;
                    obligations.effect_spans.push(at_span.join(path.span));
                    obligations.effects.push(path);
                } else {
                    obligations.open_effects = true;
                }
            } else if self.eat("&") {
                let start = self.last;
                let kind = if self.tight_kind(Kind::Keyword(Kw::Mut)) {
                    return Err(self.error(
                        Code::E0120,
                        start.join(self.current().span),
                        "invalid state clause `&mut`; expected `&^mut`, `&capture`, `&up`, `&return`, `&no(up)`, or `&detach`",
                    ));
                } else if self.current().tight_left && self.at_shared_mut() {
                    self.eat_shared_mut();
                    Some(StateKind::Share)
                } else if self.current().tight_left {
                    let k = match self.current().kind {
                        Kind::Keyword(Kw::Return) => Some(StateKind::Return),
                        Kind::Ident(IdentKind::Value) => match self.text() {
                            "capture" => Some(StateKind::Capture),
                            "up" => Some(StateKind::Environment),
                            "no" => Some(StateKind::NoUp),
                            "detach" => Some(StateKind::Detach),
                            _ => None,
                        },
                        _ => None,
                    };
                    if k.is_some() {
                        self.bump();
                    }
                    k
                } else {
                    None
                };
                let Some(kind) = kind else {
                    obligations.open_state = true;
                    continue;
                };
                if kind == StateKind::NoUp {
                    if !self.tight("(") {
                        return Err(self.error(
                            Code::E0120,
                            start.join(self.last),
                            "expected '(up)' after '&no'",
                        ));
                    }
                    self.open("(", ")", Layout::List)?;
                    self.skip_lines();
                    if self.current().kind == Kind::Ident(IdentKind::Value) && self.text() == "up" {
                        self.bump();
                    } else {
                        return Err(self.error(
                            Code::E0120,
                            self.current().span,
                            "expected 'up' inside '&no(...)'",
                        ));
                    }
                    self.skip_lines();
                    self.close(")")?;
                    obligations.state.push(StateClause {
                        kind,
                        bindings: Vec::new(),
                        span: start.join(self.last),
                    });
                    continue;
                }
                let bindings = if matches!(
                    kind,
                    StateKind::Environment | StateKind::Return | StateKind::Detach
                ) && self.tight("(")
                {
                    self.open("(", ")", Layout::List)?;
                    let items = self.list(")", |p| {
                        let storage = p.storage(false)?;
                        let mode_only = matches!(kind, StateKind::Environment | StateKind::Detach)
                            && (p.is(")") || p.is(","))
                            && !storage.variable
                            && storage.keyword_span.is_none()
                            && matches!(storage.mode, Mode::Ref | Mode::Mut | Mode::Shared);
                        let path = if mode_only {
                            if kind == StateKind::Detach {
                                if storage.mode != Mode::Mut {
                                    return Err(p.error(
                                        Code::E0120,
                                        storage.mode_span.unwrap_or(p.last),
                                        "invalid '&detach(...)' clause; expected 'mut' or parameter names",
                                    ));
                                }
                            } else if !allow_method_up
                                && matches!(storage.mode, Mode::Mut | Mode::Shared)
                            {
                                return Err(p.error(
                                    Code::E0538,
                                    storage.mode_span.unwrap_or(p.last),
                                    "`&up(mut)` and `&up(^mut)` are only allowed on record `fn` method fields; use `&up` on callable types",
                                ));
                            }
                            crate::syntax::Path {
                                span: p.last,
                                segments: Vec::new(),
                            }
                        } else {
                            if kind == StateKind::Detach
                                && (storage.variable || storage.mode != Mode::Plain)
                            {
                                return Err(p.error(
                                    Code::E0120,
                                    storage
                                        .mode_span
                                        .or(storage.keyword_span)
                                        .unwrap_or(p.last),
                                    "'&detach(param)' bindings cannot carry access or 'var' modifiers",
                                ));
                            }
                            p.path(Angle::None, false)?
                        };
                        Ok((storage, path))
                    })?;
                    if kind == StateKind::Detach && items.is_empty() {
                        return Err(self.error(
                            Code::E0120,
                            start.join(self.last),
                            "'&detach(...)' cannot be empty; write '&detach', '&detach(mut)', or '&detach(param)'",
                        ));
                    }
                    items
                } else {
                    Vec::new()
                };
                obligations.state.push(StateClause {
                    kind,
                    bindings,
                    span: start.join(self.last),
                });
            } else {
                break;
            }
        }
        Ok(obligations)
    }

    fn type_decl(&mut self, is_linear: bool, is_let: bool) -> Result<TypeDecl> {
        self.require("type")?;
        let name = self.name(Some(Word::Pascal), false)?;
        let mut generics = self.generics()?;
        let (kind, rep_vis, definition, guards, body_span) = if !is_linear
            && !is_let
            && self.eat("->")
        {
            self.skip_lines();
            let ret = self.ty()?;
            let params = std::mem::take(&mut generics);
            (
                TypeKind::Alias,
                crate::syntax::RepVisibility::Transparent,
                TypeDefinition::BuiltinFunction(params, ret),
                Vec::new(),
                None,
            )
        } else if (is_linear || is_let) && self.is("->") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                if is_let {
                    "let type cannot declare a builtin type function"
                } else {
                    "linear type cannot declare a builtin type function"
                },
            ));
        } else if self.eat("=") {
            if is_linear {
                return Err(self.error(
                    Code::E0120,
                    self.last,
                    "linear type does not use '='; write 'linear type Name(Underlying)' or 'linear type Name { ... }'",
                ));
            }
            if is_let {
                return Err(self.error(
                    Code::E0120,
                    self.last,
                    "let type does not use '='; write 'let type Name(Underlying)' or 'let type Name { ... }'",
                ));
            }
            self.skip_lines();
            let definition = if self.eat("\\") {
                if !generics.is_empty() {
                    return Err(self.error(
                        Code::E0120,
                        self.last,
                        "type function cannot also declare angle generic parameters",
                    ));
                }
                let mut params = Vec::new();
                loop {
                    let param = self.generic_param()?;
                    if param
                        .name
                        .value
                        .starts_with(|c: char| c.is_ascii_lowercase())
                        && param.bound.is_empty()
                        && param.guards.is_empty()
                    {
                        return Err(self.error(
                            Code::E0544,
                            param.name.span,
                            "value type-function parameter requires a type or guard",
                        ));
                    }
                    params.push(param);
                    if matches!(self.text(), "@" | "&") {
                        return Err(self.error(
                            Code::E0335,
                            self.current().span,
                            "type functions are pure",
                        ));
                    }
                    if !self.eat(",") || self.is("->") {
                        break;
                    }
                }
                self.require("->")?;
                self.skip_lines();
                TypeDefinition::Function(params, self.expr()?)
            } else {
                if self.eat("|") {
                    self.skip_lines();
                }
                let def = self.data_type_definition()?;
                if self.is("|>") {
                    return Err(self.error(
                        Code::E0120,
                        self.current().span,
                        "type aliases cannot carry static invariants; use a nominal type 'type Name(T) |> ...'",
                    ));
                }
                def
            };
            (
                TypeKind::Alias,
                crate::syntax::RepVisibility::Transparent,
                definition,
                Vec::new(),
                None,
            )
        } else if self.is("{") || (matches!(self.text(), "sub" | "pkg") && self.next_text() == "{")
        {
            let body_start = self.current().span;
            let rep_vis = if self.eat("sub") {
                crate::syntax::RepVisibility::Sub
            } else if self.eat("pkg") {
                crate::syntax::RepVisibility::Package
            } else {
                crate::syntax::RepVisibility::Transparent
            };
            self.open("{", "}", Layout::Block)?;
            let mut variants = Vec::new();
            self.separators();
            while !self.is("}") {
                let attrs = self.attributes()?;
                let variant = if self.eat("..") {
                    Variant::Spread(self.ty()?)
                } else {
                    let name = self.name(Some(Word::Pascal), false)?;
                    let payload = if self.tight("(") {
                        let opening = self.open("(", ")", Layout::List)?;
                        let mut fields = self.list(")", Self::ty)?;
                        if fields.is_empty() {
                            fields.push(
                                self.ast
                                    .add_ty(opening.join(self.last), crate::syntax::Type::Unit),
                            );
                        }
                        Some(fields)
                    } else {
                        None
                    };
                    if matches!(self.text(), "@" | "&") {
                        return Err(self.error(
                            Code::E0332,
                            self.current().span,
                            "variant payload cannot have effect or state clauses",
                        ));
                    }
                    Variant::Constructor {
                        name,
                        payload,
                        attrs,
                    }
                };
                variants.push(variant);
                if !self.separators() {
                    break;
                }
            }
            self.close("}")?;
            let sum_body_span = body_start.join(self.last);
            if self.is("|>") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "sum types cannot carry static invariants",
                ));
            }
            (
                TypeKind::Alias,
                rep_vis,
                TypeDefinition::Sum(variants),
                Vec::new(),
                Some(sum_body_span),
            )
        } else if self.tight("(") {
            let opening = self.open("(", ")", Layout::List)?;
            self.skip_lines();
            let rep_vis = if self.eat("sub") {
                crate::syntax::RepVisibility::Sub
            } else if self.eat("pkg") {
                crate::syntax::RepVisibility::Package
            } else {
                crate::syntax::RepVisibility::Transparent
            };
            self.skip_lines();
            if self.is(")") {
                self.close(")")?;
                let full_span = opening.join(self.last);
                match rep_vis {
                    crate::syntax::RepVisibility::Sub => {
                        if self.kind != FileKind::Interface {
                            return Err(self.error(
                                Code::E0120,
                                full_span,
                                "bodyless sealed '(sub)' type declarations are only permitted in interface files",
                            ));
                        }
                        if self.is("|>") {
                            return Err(self.error(
                                Code::E0120,
                                self.current().span,
                                "bodyless sealed types cannot carry static invariants",
                            ));
                        }
                        (
                            TypeKind::Nominal,
                            rep_vis,
                            TypeDefinition::Sealed,
                            Vec::new(),
                            Some(full_span),
                        )
                    }
                    crate::syntax::RepVisibility::Package => {
                        return Err(self.error(
                            Code::E0120,
                            full_span,
                            "bodyless sealed type must use '(sub)', not '(pkg)'",
                        ));
                    }
                    crate::syntax::RepVisibility::Transparent => {
                        return Err(self.error(
                            Code::E0120,
                            full_span,
                            "empty nominal payload; omit parentheses for a unit nominal type",
                        ));
                    }
                }
            } else {
                let mut elements = self.list(")", |p| {
                    if matches!(p.text(), "@" | "&") {
                        return Err(p.error(
                            if p.is("@") { Code::E0330 } else { Code::E0331 },
                            p.current().span,
                            "effect and state clauses cannot be used as data representations",
                        ));
                    }
                    let storage_span = p.current().span;
                    let storage = p.storage(false)?;
                    let allow_field_vis = rep_vis == crate::syntax::RepVisibility::Transparent
                        && storage.is_plain()
                        && p.is(".{");
                    let prev_allow = p.allow_record_field_vis;
                    p.allow_record_field_vis = allow_field_vis;
                    let ty_res = p.ty();
                    p.allow_record_field_vis = prev_allow;
                    let ty = ty_res?;
                    if matches!(p.text(), "@" | "&") {
                        return Err(p.error(
                            Code::E0333,
                            p.current().span,
                            "element effect/state belongs on a callable type",
                        ));
                    }
                    if p.is("|") {
                        return Err(p.error(
                            Code::E0318,
                            p.current().span,
                            "untagged union is not a data type",
                        ));
                    }
                    Ok((storage_span, storage, ty))
                })?;
                let full_span = opening.join(self.last);
                let ty = match elements.len() {
                    0 => {
                        return Err(self.error(
                            Code::E0120,
                            full_span,
                            "empty nominal payload; omit parentheses for a unit nominal type",
                        ));
                    }
                    1 => {
                        let (storage_span, storage, only) = elements
                            .pop()
                            .unwrap_or_else(|| lang_source::ice!("missing nominal payload"));
                        if !storage.is_plain() {
                            return Err(self.error(
                                Code::E0356,
                                storage_span,
                                "single nominal payload cannot carry a member storage mode",
                            ));
                        }
                        only
                    }
                    _ => {
                        // Multi-element tuple payloads cannot carry field-level visibility.
                        for &(_, _, elem_ty) in &elements {
                            if let crate::syntax::Type::Record { fields, .. } =
                                &self.ast.ty(elem_ty).value
                            {
                                for f in fields {
                                    if f.visibility != crate::syntax::RepVisibility::Transparent {
                                        return Err(self.error(
                                            Code::E0120,
                                            f.name.span,
                                            "field visibility 'sub'/'pkg' is only allowed on root fields of a nominal record type",
                                        ));
                                    }
                                }
                            }
                        }
                        let tuple = elements
                            .into_iter()
                            .map(|(_, storage, ty)| (storage, ty))
                            .collect();
                        self.ast
                            .add_ty(full_span, crate::syntax::Type::Tuple(tuple))
                    }
                };
                if matches!(self.text(), "@" | "&") {
                    return Err(self.error(
                        Code::E0613,
                        self.current().span,
                        "type declaration cannot carry effect or state clauses",
                    ));
                }
                let pipe_span = self.is("|>").then(|| self.current().span);
                let (refined_ty, guards) = self.parse_guarded_type_slot(Some(ty))?;
                let ty = refined_ty.unwrap_or(ty);
                if is_linear && (pipe_span.is_some() || !guards.is_empty()) {
                    return Err(self.error(
                        Code::E0120,
                        pipe_span
                            .or_else(|| guards.first().map(|g| g.span))
                            .unwrap_or(self.last),
                        "linear types cannot carry static invariants",
                    ));
                }
                let full_body_span = opening.join(self.last);
                (
                    TypeKind::Nominal,
                    rep_vis,
                    TypeDefinition::Data(ty),
                    guards,
                    Some(full_body_span),
                )
            }
        } else if self.is("|>") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "unit types cannot carry static invariants",
            ));
        } else if matches!(self.current().kind, Kind::Newline | Kind::Eof)
            || matches!(self.text(), ";" | "}")
        {
            if is_let {
                return Err(self.error(
                    Code::E0120,
                    name.span,
                    "unit nominal type is already a value type; omit 'let'",
                ));
            }
            (
                TypeKind::Nominal,
                crate::syntax::RepVisibility::Transparent,
                TypeDefinition::Unit,
                Vec::new(),
                None,
            )
        } else {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "nominal representations require tight parentheses, e.g. 'type Name(Underlying)' or 'type Name(.{ ... })'",
            ));
        };
        Ok(TypeDecl {
            name,
            kind,
            rep_vis,
            is_linear,
            is_let,
            generics,
            definition,
            guards,
            body_span,
        })
    }

    fn data_type_definition(&mut self) -> Result<TypeDefinition> {
        if matches!(self.text(), "@" | "&") {
            return Err(self.error(
                if self.is("@") {
                    Code::E0330
                } else {
                    Code::E0331
                },
                self.current().span,
                "effect and state clauses cannot be used as data aliases",
            ));
        }
        let ty = self.type_set(false)?;
        if matches!(self.text(), "@" | "&") {
            return Err(self.error(
                Code::E0613,
                self.current().span,
                "type alias cannot carry effect or state clauses",
            ));
        }
        Ok(TypeDefinition::Data(ty))
    }

    fn parse_forbid_item(&mut self) -> Result<crate::syntax::Path> {
        let tok = self.current();
        if !matches!(
            tok.kind,
            Kind::Ident(IdentKind::Value | IdentKind::Pascal | IdentKind::Constant)
        ) {
            return Err(self.error(
                Code::E0120,
                tok.span,
                "expected effect or behavior name in '@no(...)'",
            ));
        }
        self.path(Angle::Type, true)
    }

    fn parse_no_clause(
        &mut self,
        at_span: lang_source::span::Span,
        forbids: &mut Vec<crate::syntax::Path>,
    ) -> Result<()> {
        let no_span = self.bump().span;
        if !self.tight("(") {
            return Err(self.error(
                Code::E0120,
                at_span.join(no_span),
                "expected '(' after '@no', e.g. '@no(gc)'",
            ));
        }
        self.open("(", ")", Layout::List)?;
        let items = self.list(")", Self::parse_forbid_item)?;
        if items.is_empty() {
            return Err(self.error(
                Code::E0120,
                at_span.join(self.last),
                "empty '@no()' clause; expected one or more effect or behavior names",
            ));
        }
        for item in items {
            let item_text = self
                .file
                .text()
                .get(item.span.start..item.span.end)
                .unwrap_or("")
                .trim();
            if forbids.iter().any(|existing| {
                self.file
                    .text()
                    .get(existing.span.start..existing.span.end)
                    .unwrap_or("")
                    .trim()
                    == item_text
            }) {
                return Err(self.error(
                    Code::E0120,
                    item.span,
                    format!("duplicate entry '{item_text}' in '@no(...)'"),
                ));
            }
            forbids.push(item);
        }
        Ok(())
    }

    fn effect(&mut self) -> Result<StmtKind> {
        self.require("eff")?;
        let name = self.name(Some(Word::Pascal), false)?;
        let generics = self.generics()?;
        let rep_vis = if self.tight("(") {
            self.open("(", ")", Layout::List)?;
            self.skip_lines();
            let vis = if self.eat("sub") {
                crate::syntax::RepVisibility::Sub
            } else if self.eat("pkg") {
                crate::syntax::RepVisibility::Package
            } else {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "expected 'sub' or 'pkg' inside sealed effect declaration",
                ));
            };
            self.skip_lines();
            self.close(")")?;
            vis
        } else {
            crate::syntax::RepVisibility::Transparent
        };
        let is_ctl = if self.is("@")
            && self
                .tokens
                .get(self.pos + 1)
                .is_some_and(|t| t.tight_left && t.text(self.file) == "ctl")
        {
            self.bump();
            self.bump();
            true
        } else {
            false
        };
        if self.eat("=") {
            if rep_vis.is_sealed() {
                return Err(self.error(
                    Code::E0120,
                    self.last,
                    "effect aliases cannot be sealed with '(sub)' or '(pkg)'",
                ));
            }
            if is_ctl {
                return Err(self.error(
                    Code::E0120,
                    self.last,
                    "effect aliases cannot declare '@ctl'",
                ));
            }
            self.skip_lines();
            if self.is("|") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "effect aliases combine members with '+', not '|'",
                ));
            }
            let mut items = Vec::new();
            loop {
                if self.is("@") {
                    return Err(self.error(
                        Code::E0120,
                        self.current().span,
                        "effect alias members do not take '@' or '@no(...)'; list effect or behavior names directly",
                    ));
                }
                let tok = self.current();
                if !matches!(
                    tok.kind,
                    Kind::Ident(IdentKind::Value | IdentKind::Pascal | IdentKind::Constant)
                ) {
                    return Err(self.error(
                        Code::E0120,
                        tok.span,
                        "expected effect or behavior name in effect alias",
                    ));
                }
                let path = self.path(Angle::Type, true)?;
                if let [only] = path.segments.as_slice()
                    && only.arguments.is_empty()
                    && only.name.value == "all"
                {
                    return Err(self.error(
                        Code::E0120,
                        path.span,
                        "'all' is only valid inside '@no(all)', not in an effect alias",
                    ));
                }
                items.push(path);
                self.continue_lines(|rest| {
                    rest.first()
                        .is_some_and(|t| matches!(t.text(self.file), "+" | "|"))
                });
                if self.is("|") {
                    return Err(self.error(
                        Code::E0120,
                        self.current().span,
                        "effect aliases combine members with '+', not '|'",
                    ));
                }
                if !self.eat("+") {
                    break;
                }
                self.skip_lines();
            }
            return Ok(StmtKind::EffectAlias {
                name,
                generics,
                items,
            });
        }
        if rep_vis.is_sealed() && !self.is("{") {
            return Ok(StmtKind::Effect {
                name,
                rep_vis,
                is_ctl,
                generics,
                operations: Vec::new(),
            });
        }
        self.open("{", "}", Layout::Block)?;
        let mut operations = Vec::new();
        self.separators();
        while !self.is("}") {
            if self.is("..") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "effect spreads are not supported; compose effects with an effect alias 'eff Name = A + B'",
                ));
            }
            let start = self.current().span;
            let attrs = self.attributes()?;
            let function = self.function(false, true)?;
            operations.push(self.ast.add_stmt(
                start.join(self.last),
                Stmt {
                    visibility: Visibility::Public,
                    attrs,
                    kind: StmtKind::Function(Box::new(function)),
                },
            ));
            if !self.separators() {
                break;
            }
        }
        self.close("}")?;
        Ok(StmtKind::Effect {
            name,
            rep_vis,
            is_ctl,
            generics,
            operations,
        })
    }

    fn is_foreign_use_block(&self) -> bool {
        let mut i = self.pos + 1;
        if !matches!(
            self.tokens.get(i).map(|t| t.kind),
            Some(Kind::Ident(IdentKind::Value))
        ) {
            return false;
        }
        i += 1;
        while self
            .tokens
            .get(i)
            .is_some_and(|t| t.kind == Kind::Slash && t.tight_left)
            && self
                .tokens
                .get(i + 1)
                .is_some_and(|t| t.kind == Kind::Ident(IdentKind::Value) && t.tight_left)
        {
            i += 2;
        }
        match self.tokens.get(i).map(|t| t.kind) {
            Some(Kind::StringStart | Kind::RawString | Kind::Bytes | Kind::RawBytes) => true,
            Some(Kind::Keyword(Kw::As)) => {
                matches!(
                    self.tokens.get(i + 1).map(|t| t.kind),
                    Some(Kind::Ident(IdentKind::Pascal))
                ) && matches!(self.tokens.get(i + 2).map(|t| t.kind), Some(Kind::LBrace))
            }
            _ => false,
        }
    }

    fn parse_plain_string_spec(&mut self, what: &str) -> Result<(String, Span)> {
        if matches!(
            self.current().kind,
            Kind::RawString | Kind::Bytes | Kind::RawBytes
        ) {
            let span = self.current().span;
            self.bump();
            return Err(self.error(
                Code::E0120,
                span,
                format!("{what} must be a plain double-quoted string literal"),
            ));
        }
        let expr_id = self.string()?;
        let path_span = self.ast.expr(expr_id).span;
        let path_raw = match &self.ast.expr(expr_id).value {
            crate::syntax::Expr::Literal(lit) => {
                let raw = lit.text.as_str();
                let inner = raw
                    .strip_prefix('"')
                    .and_then(|s| s.strip_suffix('"'))
                    .unwrap_or(raw);
                if inner.contains('\\') || inner.chars().any(char::is_control) {
                    return Err(self.error(
                        Code::E0120,
                        path_span,
                        format!("{what} cannot contain escapes or control characters"),
                    ));
                }
                inner.to_owned()
            }
            _ => {
                return Err(self.error(
                    Code::E0120,
                    path_span,
                    format!("{what} cannot contain string interpolation"),
                ));
            }
        };
        Ok((path_raw, path_span))
    }

    fn decl_block(&mut self) -> Result<StmtKind> {
        self.require("use")?;
        let first = self.decl_target_segment()?;
        let mut target_span = first.span;
        let mut target = vec![first];
        while self.is("/") && self.current().tight_left {
            self.bump();
            if !self.current().tight_left {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "target path segments after '/' must be tightly attached",
                ));
            }
            let seg = self.decl_target_segment()?;
            target_span = target_span.join(seg.span);
            target.push(seg);
        }
        let module_override = if matches!(
            self.current().kind,
            Kind::StringStart | Kind::RawString | Kind::Bytes | Kind::RawBytes
        ) {
            let (spec, spec_span) = self.parse_plain_string_spec("foreign module specifier")?;
            if target.len() == 1 && target.first().is_some_and(|t| t.value == "c") {
                return Err(self.error(
                    Code::E0120,
                    spec_span,
                    "target 'c' does not accept a string module specifier",
                ));
            }
            Some((spec, spec_span))
        } else {
            None
        };
        self.require("as")?;
        let name = self.name(Some(Word::Pascal), false)?;
        self.open("{", "}", Layout::Block)?;
        let mut items = Vec::new();
        self.separators();
        while !self.is("}") {
            let start = self.current().span;
            let attrs = self.attributes()?;
            if self.eat("pub") || self.eat("pkg") {
                return Err(self.error(
                    Code::E0120,
                    start,
                    "visibility modifier belongs on the foreign 'use' header, not on inner functions",
                ));
            }
            if self.is("meta") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "'meta fn' is not allowed inside a foreign 'use' block",
                ));
            }
            let function = self.decl_function()?;
            items.push(self.ast.add_stmt(
                start.join(self.last),
                Stmt {
                    visibility: Visibility::Public,
                    attrs,
                    kind: StmtKind::Function(Box::new(function)),
                },
            ));
            if !self.separators() {
                break;
            }
        }
        self.close("}")?;
        Ok(StmtKind::ForeignUse {
            name,
            target,
            target_span,
            module_override,
            items,
        })
    }

    fn decl_target_segment(&mut self) -> Result<crate::syntax::Name> {
        let name = self.name(Some(Word::Value), false)?;
        if name.value.starts_with('_') {
            return Err(self.error(
                Code::E0101,
                name.span,
                "target path segment must be snake_case without a leading underscore",
            ));
        }
        Ok(name)
    }

    fn decl_function(&mut self) -> Result<Function> {
        let fn_span = self.require("fn")?.span;
        let name = self.name(Some(Word::Value), false)?;
        if name.value == "main" {
            return Err(self.error(
                Code::E0904,
                fn_span,
                "main cannot be declared inside a foreign 'use' block",
            ));
        }
        let generics = self.generics()?;
        if !generics.is_empty() {
            return Err(self.error(
                Code::E0120,
                name.span,
                "generic parameters are not allowed on foreign 'use' functions",
            ));
        }
        let mut signature = self.signature(true, false)?;
        self.continue_lines(|rest| {
            matches!(
                rest.first().map(|t| t.kind),
                Some(Kind::Keyword(Kw::Where) | Kind::LBrace)
            )
        });
        let (helpers, where_proofs) = if self.eat("where") {
            self.signature_where(true)?
        } else {
            (Vec::new(), Vec::new())
        };
        signature.where_proofs.extend(where_proofs);
        if self.is("{") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "foreign 'use' functions cannot have a body",
            ));
        }
        Ok(Function {
            name,
            is_meta: false,
            generics,
            signature,
            helpers,
            body: None,
        })
    }

    fn resource_decl(&mut self) -> Result<crate::syntax::ResourceDecl> {
        self.require("use")?;
        let (path_raw, path_span) = self.parse_plain_string_spec("declarative resource path")?;
        self.require("as")?;
        let name = self.name(Some(Word::Constant), false)?;
        self.require(":")?;
        let kind = match self.text() {
            "str" => {
                self.bump();
                crate::syntax::ResourceKind::Str
            }
            "bytes" => {
                self.bump();
                crate::syntax::ResourceKind::Bytes
            }
            _ => {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "declarative resource type must be 'str' or 'bytes'",
                ));
            }
        };
        Ok(crate::syntax::ResourceDecl {
            path_raw,
            path_span,
            name,
            kind,
        })
    }

    fn binding(&mut self, is_meta: bool, top: bool) -> Result<StmtKind> {
        let variable = self.eat("var");
        let keyword_span = if variable {
            Some(self.last)
        } else {
            Some(self.require("let")?.span)
        };
        let (mode, mode_span) = self.mode_spanned(&[Mode::Mut, Mode::Ref, Mode::Shared, Mode::Via]);
        if variable && mode == Mode::Via {
            return Err(self.error(Code::E0403, self.last, "var binding cannot use via mode"));
        }
        if top && (variable || mode != Mode::Plain) {
            return Err(self.error(
                Code::E0906,
                self.last,
                "top-level bindings cannot retain mutable or live state",
            ));
        }
        let pattern = if variable || is_meta {
            let name = if is_meta {
                let role = match self.current().kind {
                    Kind::Ident(IdentKind::Value) => Some(Word::Value),
                    _ => Some(Word::Constant),
                };
                self.name(role, true)?
            } else {
                self.name(Some(Word::Value), true)?
            };
            let kind = if name.value == "_" {
                crate::syntax::Pattern::Wildcard
            } else {
                crate::syntax::Pattern::Binding(Storage::default(), name.clone())
            };
            self.ast.add_pattern(name.span, kind)
        } else {
            if matches!(self.current().kind, Kind::Ident(IdentKind::Constant))
                && !self.lookahead_is_range_pattern()
            {
                return Err(self.error(
                    Code::E0101,
                    self.current().span,
                    "plain binding requires a value name",
                ));
            }
            self.pattern(false)?
        };
        let (mut ty, mut guards, guard_pipe_span) = if self.eat(":") {
            self.skip_lines();
            let base = self.type_union(false)?;
            let pipe_span = self.is("|>").then(|| self.current().span);
            let (ty, guards) = self.parse_guarded_type_slot(Some(base))?;
            (ty, guards, pipe_span)
        } else {
            let pipe_span = self.is("|>").then(|| self.current().span);
            let (ty, guards) = self.parse_guarded_type_slot(None)?;
            (ty, guards, pipe_span)
        };
        if let Some(first_span) = guards.first().map(|g| g.span).or(guard_pipe_span)
            && (variable || mode != Mode::Plain)
        {
            return Err(self.error(
                Code::E0120,
                first_span,
                "static proof guards are only allowed on immutable 'let' bindings",
            ));
        }
        if matches!(self.text(), "@" | "&") {
            return Err(self.error(
                Code::E0613,
                self.current().span,
                "value binding cannot carry effect or state clauses",
            ));
        }
        self.require("=")?;
        self.skip_lines();
        let value = Some(self.expr()?);
        self.continue_lines(|rest| {
            rest.first()
                .is_some_and(|t| t.kind == Kind::Keyword(Kw::Else))
        });
        let fallback = if self.eat("else") {
            if variable || is_meta {
                return Err(self.error(
                    Code::E0120,
                    self.last,
                    "else fallback is only permitted on let bindings",
                ));
            }
            if !guards.is_empty() {
                let first_span = guards.first().map(|g| g.span).unwrap_or(self.last);
                let end_span = guards.last().map(|g| g.span).unwrap_or(first_span);
                let preds = guards
                    .drain(..)
                    .map(crate::syntax::RefinementPred::Named)
                    .collect();
                let (span, base_opt) = if let Some(base_ty) = ty {
                    (self.ast.ty(base_ty).span.join(end_span), Some(base_ty))
                } else {
                    (first_span.join(end_span), None)
                };
                ty = Some(
                    self.ast
                        .add_ty(span, crate::syntax::Type::Refined(base_opt, preds)),
                );
            }
            self.skip_lines();
            Some(self.block()?)
        } else {
            None
        };
        Ok(StmtKind::Binding(Box::new(crate::syntax::Binding {
            storage: Storage {
                variable,
                mode,
                keyword_span,
                mode_span,
                ..Storage::default()
            },
            pattern,
            ty,
            guards,
            value,
            fallback,
            is_meta,
        })))
    }

    pub(super) fn handler(&mut self) -> Result<Handler> {
        let is_ctl = if self.eat("@") {
            let at_span = self.last;
            if self.current().tight_left
                && self.current().kind == Kind::Ident(IdentKind::Value)
                && self.text() == "ctl"
            {
                self.bump();
                true
            } else {
                return Err(self.error(Code::E0120, at_span, "expected '@ctl' on handler arm"));
            }
        } else {
            false
        };
        let operation = self.path(Angle::Type, false)?;
        self.require("=")?;
        self.skip_lines();
        let (mode, mode_span) = self.mode_spanned(ARGUMENT);
        Ok(Handler {
            is_ctl,
            operation,
            mode,
            mode_span,
            value: self.expr()?,
        })
    }

    pub(super) fn is_handler_arm(&self) -> bool {
        if self.at_kind(Kind::At) {
            return true;
        }
        let mut look = self.lookahead();
        let mut seen_sep = false;
        loop {
            match look.kind() {
                Some(Kind::Ident(IdentKind::Pascal)) => {
                    look.advance();
                    if look.kind() == Some(Kind::Lt) {
                        let mut depth = 0usize;
                        while let Some(tok) = look.current() {
                            match tok.kind {
                                Kind::Lt => depth += 1,
                                Kind::Gt => {
                                    depth -= 1;
                                    look.advance();
                                    if depth == 0 {
                                        break;
                                    }
                                    continue;
                                }
                                Kind::Eof => return false,
                                _ => {}
                            }
                            look.advance();
                        }
                        if depth != 0 {
                            return false;
                        }
                    }
                    if look.kind() == Some(Kind::ColonColon) {
                        seen_sep = true;
                        look.advance();
                    } else {
                        return look.kind() == Some(Kind::Eq);
                    }
                }
                Some(Kind::Ident(IdentKind::Value)) if seen_sep => {
                    look.advance();
                    return look.kind() == Some(Kind::Eq);
                }
                _ => return false,
            }
        }
    }

    fn import(&mut self) -> Result<Import> {
        let span = self.require("use")?.span;
        let mut file = None;
        let mut modules = Vec::new();
        if self.next_text() == "/" {
            let token = self.current();
            let root = if self.eat("pkg") {
                self.owned(token)
            } else {
                self.name(Some(Word::Value), false)?
            };
            let mut segments = vec![root];
            while self.eat("/") {
                let token = self.current();
                if matches!(token.kind, Kind::Primitive(_) | Kind::Keyword(_)) {
                    self.bump();
                    segments.push(self.owned(token));
                } else {
                    segments.push(self.name(Some(Word::Value), false)?);
                }
            }
            file = Some(segments);
        } else if self.next_text() == "::" {
            modules.push(self.name(Some(Word::Pascal), false)?);
        } else {
            return Err(self.error(
                Code::E0208,
                span,
                "import requires a package path or qualified module",
            ));
        }
        let target = loop {
            if !self.eat("::") {
                let alias = if self.eat("as") {
                    Some(self.name(Some(Word::Pascal), false)?)
                } else {
                    None
                };
                break ImportTarget::Module(alias);
            }
            if self.eat("*") {
                break ImportTarget::Glob;
            }
            if self.is("(") {
                self.open("(", ")", Layout::List)?;
                let items = self.list(")", Self::import_item)?;
                break ImportTarget::Items(items);
            }
            if self.next_text() == "::" {
                modules.push(self.name(Some(Word::Pascal), false)?);
            } else {
                break ImportTarget::Items(vec![self.import_item()?]);
            }
        };
        Ok(Import {
            file,
            modules,
            target,
        })
    }

    fn import_item(&mut self) -> Result<(crate::syntax::Name, Option<crate::syntax::Name>)> {
        let name = self.name(None, false)?;
        let alias = if self.eat("as") {
            Some(self.name(None, false)?)
        } else {
            None
        };
        Ok((name, alias))
    }
}
