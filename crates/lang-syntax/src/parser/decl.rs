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
                                        "'@no(...)' must appear before module declarations",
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

    pub(super) fn statement(&mut self, context: Context) -> Result<StmtId> {
        let start = self.current().span;
        let attrs = if context == Context::Block {
            Vec::new()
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
        let meta = self.is("meta")
            && (self.next_text() == "let" || self.is_fn_decl_start_at(self.pos + 1));
        if meta {
            self.bump();
        }
        let type_modifier = contextual_type_modifier_at(self.tokens, self.file.text(), self.pos);
        let is_linear_type = type_modifier == Some(ContextualTypeModifier::Linear);
        let is_type_decl = self.is("type") || is_linear_type;
        let is_with_fn = self.is("with") && self.is_fn_decl_start_at(self.pos + 1);
        let is_macro = self.is("quote") && self.next_text() == "fn";
        let function_macro = self.function_macro_prefix()?;
        let is_fn_decl = self.is_fn_decl_start_at(self.pos);
        let declaration = is_macro
            || is_fn_decl
            || matches!(self.text(), "eff" | "sub")
            || is_type_decl
            || is_with_fn;
        if context == Context::Block && declaration {
            return Err(self
                .error(
                    Code::E0702,
                    start,
                    "local declaration belongs in a trailing where clause",
                )
                .with_help(
                    "move local `fn`/`type`/`eff` declarations to a `where` section at the end of the enclosing block",
                ));
        }
        if context == Context::BlockWhere && (!declaration || self.is("sub")) {
            return Err(self
                .error(
                    Code::E0702,
                    start,
                    "invalid declaration in block where clause",
                )
                .with_help(
                    "block `where` clauses accept local `fn`, `type`, and `eff` declarations (not `sub` or runtime statements)",
                ));
        }
        if context == Context::SignatureWhere
            && (!declaration
                || matches!(self.text(), "sub" | "eff")
                || (is_fn_decl && !meta)
                || is_with_fn)
        {
            return Err(self
                .error(
                    Code::E0702,
                    start,
                    "invalid declaration in signature where clause",
                )
                .with_help(
                    "signature `where` clauses accept static constraints, local `type`, and `meta fn` declarations",
                ));
        }
        if context == Context::LoopWhere && !is_type_decl {
            return Err(self
                .error(
                    Code::E0702,
                    start,
                    "loop where clause only admits static invariants and local type declarations",
                )
                .with_help(
                    "use `where <invariant>` or local `type` declarations in a loop `where` clause",
                ));
        }
        let kind = if meta
            && self.is("fn")
            && matches!(context, Context::Module | Context::Sub | Context::Snippet)
            && let Some(definition) = self.structural_function()
        {
            StmtKind::Macro(Box::new(definition))
        } else {
            match self.text() {
                "quote" if is_macro => {
                    if !matches!(context, Context::Module | Context::Sub | Context::Snippet) {
                        return Err(
                            self.unexpected("macro definitions belong at module or sub level")
                        );
                    }
                    StmtKind::Macro(Box::new(self.macro_definition(true)?))
                }
                "with" if is_with_fn => {
                    if meta {
                        return Err(self.error(
                            Code::E0120,
                            start,
                            "'with fn' cannot be combined with 'meta'",
                        ));
                    }
                    self.bump();
                    let write_mode = self.parse_fn_write_mode()?;
                    if self.next_text() == "main" {
                        return Err(self.error(
                            Code::E0904,
                            start,
                            "main must be an ordinary function in the executable root",
                        ));
                    }
                    StmtKind::Function(Box::new(
                        self.function(false, false, true, write_mode, None)?,
                    ))
                }
                _ if is_fn_decl => {
                    let write_mode = self.parse_fn_write_mode()?;
                    if self.next_text() == "main"
                        && (meta
                            || write_mode != Mode::Plain
                            || context == Context::Sub
                            || context == Context::Module && self.kind != FileKind::Executable)
                    {
                        return Err(self.error(
                            Code::E0904,
                            start,
                            "main must be an ordinary function in the executable root",
                        ));
                    }
                    StmtKind::Function(Box::new(self.function(
                        meta,
                        false,
                        false,
                        write_mode,
                        function_macro,
                    )?))
                }
                "type" => StmtKind::Type(Box::new(self.type_decl(false)?)),
                "linear" if is_linear_type => {
                    self.bump();
                    StmtKind::Type(Box::new(self.type_decl(true)?))
                }
                "sub" => {
                    self.bump();
                    let name = self.name(Some(Word::Pascal), false)?;
                    self.open("{", "}", Layout::Block)?;
                    let items = self.sequence(Some("}"), Context::Sub)?;
                    self.close("}")?;
                    StmtKind::Sub { name, items }
                }
                "@" if self.peek_token(1).is_some_and(|t| {
                    t.tight_left
                        && t.kind == Kind::Ident(IdentKind::Value)
                        && t.text(self.file) == "no"
                }) =>
                {
                    if !matches!(context, Context::Module | Context::Sub | Context::Snippet) {
                        return Err(self
                        .error(
                            Code::E0120,
                            start,
                            "'@no(...)' directive is only allowed at the top of a file or 'sub' block",
                        )
                        .with_help(
                            "move `@no(...)` to the top of the file or `sub` block, or attach it to a function signature",
                        ));
                    }
                    if visibility != Visibility::Private || meta {
                        return Err(self.error(
                            Code::E0120,
                            start,
                            "visibility and meta modifiers cannot be applied to '@no(...)'",
                        ));
                    }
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
                }
                "eff" => self.effect()?,
                "ffi" => {
                    if meta {
                        return Err(self.error(
                            Code::E0120,
                            start,
                            "meta modifier cannot be applied to an 'ffi' block",
                        ));
                    }
                    if !matches!(context, Context::Module | Context::Sub | Context::Snippet) {
                        return Err(self.error(
                            Code::E0120,
                            start,
                            "'ffi' declaration is only allowed at module or sub top level",
                        ));
                    }
                    self.ffi_block()?
                }
                "use" => StmtKind::Import(self.import()?),
                "let" | "var" => self.binding(meta, top)?,
                "defer" if !top => {
                    self.bump();
                    let guarded = self.tight_kind(Kind::Question);
                    if guarded {
                        self.bump();
                    }
                    let target = if guarded
                        && self.current().kind == Kind::Ident(IdentKind::Value)
                        && self.next_text() == "{"
                    {
                        Some(self.name(Some(Word::Value), false)?)
                    } else {
                        None
                    };
                    let body = if self.is("{") {
                        self.block()?
                    } else {
                        self.expr()?
                    };
                    if guarded
                        && target.is_none()
                        && matches!(self.ast.expr(body).value, crate::syntax::Expr::Block { .. })
                    {
                        return Err(self.error(
                            Code::E0120,
                            self.ast.expr(body).span,
                            "a 'defer?' block requires a target binding before '{'",
                        ));
                    }
                    StmtKind::Defer {
                        guarded,
                        target,
                        body,
                    }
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
                                return Err(
                                    self.unexpected("expected a handler arm in 'with { ... }'")
                                );
                            }
                            handlers.push(self.handler()?);
                            if !self.separators() {
                                break;
                            }
                        }
                        if handlers.is_empty() {
                            return Err(self.unexpected(
                                "expected at least one handler arm in 'with { ... }'",
                            ));
                        }
                        self.close("}")?;
                        StmtKind::With(handlers)
                    } else if self.is_handler_arm() {
                        StmtKind::With(vec![self.handler()?])
                    } else {
                        let call = self.expression(
                            2,
                            super::expr::ExprContext {
                                stop_at_as: true,
                                ..super::expr::ExprContext::default()
                            },
                        )?;
                        let target_expr = match &self.ast.expr(call).value {
                            crate::syntax::Expr::Unary { op, value } if op.value == "^" => *value,
                            _ => call,
                        };
                        if !matches!(
                            self.ast.expr(target_expr).value,
                            crate::syntax::Expr::Call { .. }
                        ) {
                            return Err(self.error(
                            Code::E0120,
                            self.ast.expr(call).span,
                            "with statement requires explicit call parentheses (e.g. 'with Io::host()')",
                        ));
                        }
                        self.continue_lines(|rest| {
                            rest.first()
                                .is_some_and(|t| t.kind == Kind::Keyword(Kw::As))
                        });
                        let binding = if self.eat("as") {
                            self.skip_lines();
                            Some(self.pattern_for_with()?)
                        } else {
                            None
                        };
                        StmtKind::WithCall { call, binding }
                    }
                }
                "meta" | "macro"
                    if top
                        && (visibility == Visibility::Private || self.is("macro"))
                        && attrs.is_empty() =>
                {
                    StmtKind::Expr(self.atom(super::expr::ExprContext::default())?)
                }
                _ if !top && visibility == Visibility::Private && attrs.is_empty() => {
                    StmtKind::Expr(self.expr()?)
                }
                _ => return Err(self.unexpected("expected a declaration")),
            }
        };
        if !attrs.is_empty()
            && (matches!(
                kind,
                StmtKind::Binding(_)
                    | StmtKind::Import(_)
                    | StmtKind::ModuleForbids(_)
                    | StmtKind::ForeignUse { .. }
                    | StmtKind::Defer { .. }
                    | StmtKind::With(_)
                    | StmtKind::WithCall { .. }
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

    pub(super) fn attributes(&mut self) -> Result<Vec<ExprId>> {
        let mut attrs = Vec::new();
        while self.is("meta") && self.peek_token(1).is_some_and(|t| t.kind == Kind::LBracket) {
            self.bump();
            self.open("[", "]", Layout::List)?;
            attrs.extend(self.list("]", Self::expr)?);
            self.skip_lines();
        }
        Ok(attrs)
    }

    pub(super) fn is_fn_decl_start_at(&self, idx: usize) -> bool {
        let Some(tok) = self.tokens.get(idx) else {
            return false;
        };
        let text = tok.text(self.file);
        if text == "fn" {
            return true;
        }
        if matches!(text, "mut" | "ref") {
            return self
                .tokens
                .get(idx + 1)
                .is_some_and(|next| next.text(self.file) == "fn");
        }
        if tok.kind == Kind::Caret
            && self
                .tokens
                .get(idx + 1)
                .is_some_and(|t| t.tight_left && t.kind == Kind::Keyword(Kw::Mut))
        {
            return self
                .tokens
                .get(idx + 2)
                .is_some_and(|next| next.text(self.file) == "fn");
        }
        false
    }

    fn parse_fn_write_mode(&mut self) -> Result<Mode> {
        if self.at_shared_mut() {
            self.eat_shared_mut();
            Ok(Mode::Shared)
        } else if self.eat("mut") {
            Ok(Mode::Mut)
        } else if self.eat("ref") {
            Ok(Mode::Ref)
        } else {
            Ok(Mode::Plain)
        }
    }

    fn function(
        &mut self,
        meta: bool,
        operation: bool,
        is_with: bool,
        write_mode: Mode,
        function_macro: Option<crate::syntax::Path>,
    ) -> Result<Function> {
        self.require("fn")?;
        let name = self.name(Some(Word::Value), false)?;
        let generics = self.generics()?;
        let mut signature = self.signature(true, operation, is_with)?;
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
        let body = if let Some(path) = function_macro {
            Some(self.macro_function_body(path)?)
        } else if self.is("{") && !operation {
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
            is_with,
            write_mode,
            generics,
            signature,
            helpers,
            body,
        })
    }

    pub(super) fn loop_spec(&mut self) -> Result<LoopSpec> {
        let mut spec = LoopSpec::default();
        self.continue_lines(|rest| {
            matches!(
                rest.first().map(|t| t.kind),
                Some(Kind::Keyword(Kw::Where) | Kind::LBrace)
            )
        });
        if self.eat("where") {
            if self.is("{") {
                return Err(self
                    .error(
                        Code::E0120,
                        self.current().span,
                        "'where' clauses do not use '{ ... }'",
                    )
                    .with_help("list clauses directly after `where` before the loop body `{`"));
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
                    return Err(self
                        .error(
                            Code::E0120,
                            self.current().span,
                            "loop where clauses use invariants without '->'",
                        )
                        .with_help("write the invariant predicate directly after `where`, e.g. `where Len<out> == i`"));
                } else if self.is_where_proof_start() {
                    let start = self.current().span;
                    let pred = self.refinement_pred(false)?;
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
            return Err(self
                .error(
                    Code::E0120,
                    self.current().span,
                    "termination measure requires tight 'recur(...)'",
                )
                .with_help("remove whitespace between `recur` and `(`: `where recur(n)`"));
        }
        self.open("(", ")", Layout::List)?;
        let measures = self.list(")", Self::type_static_expr)?;
        if measures.is_empty() {
            return Err(self
                .error(
                    Code::E0120,
                    self.last,
                    "'recur(...)' termination measure requires at least one integer expression",
                )
                .with_help(
                    "pass a non-negative decreasing integer expression, e.g. `where recur(n)`",
                ));
        }
        Ok(measures)
    }

    fn is_where_proof_start(&self) -> bool {
        if self.is("->")
            || (self.is("macro") && matches!(self.next_text(), "(" | "{"))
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
            | Kind::Ident(IdentKind::Pascal) => true,
            Kind::Ident(IdentKind::Value) => {
                contextual_type_modifier_at(self.tokens, self.file.text(), self.pos).is_none()
            }
            _ => false,
        }
    }

    fn is_bodyless_boundary_at(&self, pos: usize) -> bool {
        let kind = self.tokens.get(pos).map(|t| t.kind);
        // A signature helper may be a `meta fn`, never a runtime function.
        matches!(kind, Some(Kind::Keyword(Kw::Pub | Kw::Pkg) | Kind::RBrace))
            || self.is_fn_decl_start_at(pos)
            || (kind == Some(Kind::Keyword(Kw::With)) && self.is_fn_decl_start_at(pos + 1))
    }

    fn is_top_decl_after_bodyless_where(&self) -> bool {
        if self.is_bodyless_boundary_at(self.pos) {
            return true;
        }
        if self.is("meta") && self.peek_token(1).is_some_and(|t| t.kind == Kind::LBracket) {
            let mut look = self.lookahead();
            while look.kind() == Some(Kind::Keyword(Kw::Meta))
                && look.peek(1).is_some_and(|t| t.kind == Kind::LBracket)
            {
                look.advance();
                look.advance();
                let mut depth = 1usize;
                while let Some(tok) = look.current() {
                    match tok.kind {
                        Kind::LBracket => depth += 1,
                        Kind::RBracket => {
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
                look.skip_newlines();
            }
            return self.is_bodyless_boundary_at(look.pos());
        }
        false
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
                && self.is_top_decl_after_bodyless_where()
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
                    let pred = self.refinement_pred(false)?;
                    if is_exit {
                        crate::syntax::WhereProofKind::Exit(pred)
                    } else {
                        crate::syntax::WhereProofKind::Entry(pred)
                    }
                };
                let span = start.join(self.last);
                proofs.push(WhereProof { kind, span });
                let before_sep = (self.pos, self.last);
                let had_sep = self.separators();
                let next_is_proof = self.is_where_proof_start();
                let stops_bodyless = if operation {
                    !next_is_proof
                } else {
                    helpers.is_empty() && self.is_top_decl_after_bodyless_where()
                        || self.current().kind == Kind::Eof
                };
                if stops_bodyless {
                    if had_sep {
                        (self.pos, self.last) = before_sep;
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

    pub(super) fn signature(
        &mut self,
        named: bool,
        parameter_types: bool,
        is_with: bool,
    ) -> Result<Signature> {
        self.open("(", ")", Layout::List)?;
        let params = self.list(")", |p| p.parameter(named, parameter_types))?;
        let params_close_span = self.last;
        let obligations = self.obligations(is_with)?;
        self.continue_lines(|rest| rest.first().is_some_and(|t| t.kind == Kind::Arrow));
        let arrow_span = self.require("->")?.span;
        self.skip_lines();
        let allowed_modes: &[Mode] = if is_with {
            &[Mode::New, Mode::Ref, Mode::Mut, Mode::Shared, Mode::Via]
        } else {
            &[Mode::New, Mode::Ref, Mode::Shared, Mode::Via]
        };
        let (result_mode, result_mode_start) = self.mode_spanned(allowed_modes);
        let mut result_sources = Vec::new();
        let mut result_contained = Vec::new();
        if (matches!(result_mode, Mode::Ref | Mode::Shared | Mode::Via) && self.tight("(")) {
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
        } else if matches!(result_mode, Mode::Ref | Mode::Shared) && !is_with {
            let mode_kw = result_mode.as_str().unwrap_or("ref");
            return Err(self.error(
                Code::E0120,
                result_mode_start.unwrap_or(arrow_span),
                format!("return provenance requires tightly attached parentheses, e.g. '-> {mode_kw}(x) T'"),
            ));
        } else if result_mode == Mode::Via && named && !is_with {
            return Err(self.error(
                Code::E0545,
                result_mode_start.unwrap_or(arrow_span),
                "named '-> via' return requires explicit source parameter(s), e.g. '-> via(x) T'",
            ));
        } else if result_mode == Mode::New && self.tight("(") {
            let start_p = self.current().span;
            self.open("(", ")", Layout::List)?;
            result_contained = self.list(")", |p| {
                let storage = p.storage(false)?;
                if storage.variable {
                    return Err(p.error(
                        Code::E0120,
                        storage.keyword_span.unwrap_or(p.last),
                        "'-> new(...)' provenance sources cannot be 'var'",
                    ));
                }
                let path = p.path(Angle::None, false)?;
                Ok((storage, path))
            })?;
            if result_contained.is_empty() {
                return Err(self.error(
                    Code::E0120,
                    start_p.join(self.last),
                    "'-> new(...)' requires at least one source binding",
                ));
            }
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
        let result = self.parse_refined_type_slot(Some(base))?;
        let where_proofs = Vec::new();
        Ok(Signature {
            is_ctl: false,
            is_linear: false,
            ctl_span: None,
            params,
            params_close_span,
            obligations,
            arrow_span,
            result_mode,
            result_mode_span,
            result_sources,
            result_contained,
            result,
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
        let ty = if (types_only && name.is_none() && !self.is("|>")) || self.eat(":") {
            let base = self.type_union(false)?;
            self.parse_refined_type_slot(Some(base))?
        } else if self.is("|>") {
            self.parse_refined_type_slot(None)?
        } else if named
            && matches!(
                self.current().kind,
                Kind::Primitive(_) | Kind::Ident(IdentKind::Pascal)
            )
        {
            self.require(":")?;
            self.parse_refined_type_slot(None)?
        } else {
            self.parse_refined_type_slot(None)?
        };
        let default = if (!types_only || named) && self.eat("=") {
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
            default,
        })
    }

    pub(super) fn obligations(&mut self, allow_with: bool) -> Result<Obligations> {
        let mut obligations = Obligations::default();
        loop {
            self.continue_lines(|rest| {
                matches!(rest.first().map(|t| t.kind), Some(Kind::At | Kind::Amp))
            });
            if self.eat("@") {
                let at_span = self.last;
                if self.tight_kind(Kind::DotDot) {
                    self.bump();
                    obligations.open_effects = true;
                    continue;
                }
                if self.tight_kind(Kind::Amp) {
                    self.bump();
                    if self.tight_kind(Kind::DotDot) {
                        return Err(self.error(
                            Code::E0120,
                            at_span.join(self.current().span),
                            "redundant '..' in '@&..'; write '@&' for open effects and state",
                        ));
                    }
                    if self.current().tight_left
                        && matches!(
                            self.current().kind,
                            Kind::Ident(_) | Kind::Keyword(_) | Kind::Primitive(_)
                        )
                    {
                        return Err(self.error(
                            Code::E0120,
                            at_span.join(self.current().span),
                            "expected whitespace between '@' and '&' clauses, or write '@&' for open effects and state",
                        ));
                    }
                    obligations.open_effects = true;
                    obligations.open_state = true;
                    continue;
                }
                if self.text() == "fn" && self.current().tight_left {
                    return Err(self.error(
                        Code::E0120,
                        at_span.join(self.current().span),
                        "unexpected keyword 'fn' after '@'; use '@.. @no(ctl)' for direct-only open effects",
                    ));
                }
                if self.text() == "with"
                    && self.current().tight_left
                    && self.current().kind == Kind::Keyword(Kw::With)
                {
                    if !allow_with {
                        return Err(self.error(
                            Code::E0120,
                            at_span.join(self.current().span),
                            "'@with(...)' is only allowed on 'with fn' declarations",
                        ));
                    }
                    self.parse_with_clause(
                        at_span,
                        &mut obligations.with_effects,
                        &mut obligations.with_effect_spans,
                    )?;
                    continue;
                }
                if self.text() == "no"
                    && self.current().tight_left
                    && self.current().kind == Kind::Ident(IdentKind::Value)
                {
                    self.parse_no_clause(at_span, &mut obligations.forbids)?;
                    continue;
                }
                let effect = matches!(
                    self.current().kind,
                    Kind::Ident(IdentKind::Value | IdentKind::Pascal) | Kind::Primitive(_)
                );
                if effect && self.current().tight_left {
                    let path = self.path(Angle::Type, true)?;
                    obligations.effect_spans.push(at_span.join(path.span));
                    obligations.effects.push(path);
                } else {
                    return Err(self.error(
                        Code::E0120,
                        at_span,
                        "open effect row requires '@..' (or '@&' for open effects and state)",
                    ));
                }
            } else if self.eat("&") {
                let start = self.last;
                if self.tight_kind(Kind::DotDot) {
                    self.bump();
                    obligations.open_state = true;
                    continue;
                }
                if self.tight_kind(Kind::Keyword(Kw::Mut))
                    || (self.current().tight_left && self.at_shared_mut())
                    || self.tight_kind(Kind::Keyword(Kw::Return))
                    || (self.current().tight_left
                        && self.current().kind == Kind::Ident(IdentKind::Value)
                        && self.text() == "capture")
                {
                    return Err(self.error(
                        Code::E0120,
                        start.join(self.current().span),
                        "invalid state clause; expected '&up', '&up(ref|mut|^mut|...)', '&no(up)', '&detach', or open '&..'",
                    ));
                }
                let kind = if self.current().tight_left {
                    let k = match self.current().kind {
                        Kind::Ident(IdentKind::Value) => match self.text() {
                            "up" => Some(StateKind::Environment),
                            "no" => Some(StateKind::NoUp),
                            "detach" => Some(StateKind::Detach),
                            "env" => Some(StateKind::Env),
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
                    return Err(self.error(
                        Code::E0120,
                        start,
                        "open state row requires '&..' (or '@&' for open effects and state)",
                    ));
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
                if kind == StateKind::Env {
                    if self.tight("(") {
                        return Err(self.error(
                            Code::E0120,
                            self.current().span,
                            "'&env' does not take arguments",
                        ));
                    }
                    obligations.state.push(StateClause {
                        kind,
                        bindings: Vec::new(),
                        span: start.join(self.last),
                    });
                    continue;
                }
                let bindings = if matches!(kind, StateKind::Environment | StateKind::Detach)
                    && self.tight("(")
                {
                    self.open("(", ")", Layout::List)?;
                    let items = self.list(")", |p| {
                        let storage = p.storage(false)?;
                        let mode_only = kind == StateKind::Environment
                            && (p.is(")") || p.is(","))
                            && !storage.variable
                            && storage.keyword_span.is_none()
                            && matches!(storage.mode, Mode::Ref | Mode::Mut | Mode::Shared);
                        let path = if mode_only {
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
                                    "'&detach(...)' accepts only plain parameter names (use '&up(mut) &detach' for detached mutable captures)",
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
                            "'&detach(...)' cannot be empty; write '&detach' or '&detach(param)'",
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

    fn parse_decl_rep_vis(
        &mut self,
        kw: &str,
    ) -> Result<(crate::syntax::RepVisibility, Option<Span>)> {
        if self.tight("(") {
            self.open("(", ")", Layout::List)?;
            self.skip_lines();
            let vis = if self.eat("sub") {
                (crate::syntax::RepVisibility::Sub, Some(self.last))
            } else if self.eat("pkg") {
                (crate::syntax::RepVisibility::Package, Some(self.last))
            } else {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    format!("expected 'sub' or 'pkg' inside '{kw}(...)'"),
                ));
            };
            self.skip_lines();
            self.close(")")?;
            Ok(vis)
        } else if matches!(self.text(), "sub" | "pkg") {
            let found = self.text();
            Err(self.error(
                Code::E0120,
                self.current().span,
                format!("write '{kw}({found})' instead of '{kw} {found}'"),
            ))
        } else {
            Ok((crate::syntax::RepVisibility::Transparent, None))
        }
    }

    fn type_decl(&mut self, is_linear: bool) -> Result<TypeDecl> {
        let type_span = self.require("type")?.span;
        let (rep_vis, rep_vis_span) = self.parse_decl_rep_vis("type")?;
        if self.eat("fn") {
            if is_linear {
                return Err(self.error(
                    Code::E0120,
                    type_span,
                    "'linear' cannot be placed before 'type fn'; write 'type fn Name<...> -> linear type nom' or '-> linear type sum'",
                ));
            }
            if rep_vis.is_sealed() {
                return Err(self.error(
                    Code::E0120,
                    rep_vis_span.unwrap_or(type_span),
                    "place '(sub)' or '(pkg)' on the return type, e.g. 'type fn Name<...> -> type(sub) nom' or '-> type(sub) sum'",
                ));
            }
            return self.type_fn_decl();
        }
        if self.current().kind == Kind::Ident(IdentKind::Value) && self.text() == "nom" {
            self.bump();
            return self.nominal_type_decl(is_linear, rep_vis, rep_vis_span);
        }
        if self.current().kind == Kind::Ident(IdentKind::Value) && self.text() == "sum" {
            self.bump();
            return self.sum_type_decl(is_linear, rep_vis, rep_vis_span);
        }
        if is_linear {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "expected 'nom' or 'sum' after 'linear type', e.g. 'linear type nom Name(...)' or 'linear type sum Name { ... }'",
            ));
        }
        if rep_vis.is_sealed() {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "expected 'nom' or 'sum' after 'type(sub)'/'type(pkg)', e.g. 'type(sub) nom Name(...)' or 'type(sub) sum Name { ... }'",
            ));
        }
        let name = self.name(Some(Word::Pascal), false)?;
        let generics = self.generics()?;
        if !self.eat("=") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "type aliases require '='; use 'type nom Name(...)' for nominal types, 'type sum Name { ... }' for sum types, or 'type fn Name<...> -> Ret' for type functions",
            ));
        }
        self.skip_lines();
        if self.eat("|") {
            self.skip_lines();
        }
        let definition = self.data_type_definition()?;
        if self.is("|>") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "type aliases cannot carry static invariants; use 'type nom Name(T) |> ...'",
            ));
        }
        Ok(TypeDecl {
            name,
            kind: TypeKind::Alias,
            rep_vis: crate::syntax::RepVisibility::Transparent,
            rep_vis_span: None,
            is_linear: false,
            generics,
            definition,
            body_span: None,
        })
    }

    fn type_fn_decl(&mut self) -> Result<TypeDecl> {
        let name = self.name(Some(Word::Pascal), false)?;
        let params = self.generics()?;
        for param in &params {
            if param.is_effect {
                return Err(self.error(Code::E0613, param.name.span, "type functions are pure"));
            }
            if param
                .name
                .value
                .starts_with(|c: char| c.is_ascii_lowercase())
                && param.bound.is_empty()
            {
                return Err(self.error(
                    Code::E0544,
                    param.name.span,
                    "value type-function parameter requires a type or guard",
                ));
            }
        }
        if matches!(self.text(), "@" | "&") {
            return Err(self.error(Code::E0613, self.current().span, "type functions are pure"));
        }
        self.require("->")?;
        self.skip_lines();
        let (ret, kind, rep_vis, rep_vis_span, is_linear) = self.parse_type_fn_return()?;
        let body_start = self.current().span;
        let (definition, body_span) = if self.is("{") {
            let body = self.block()?;
            let bspan = body_start.join(self.last);
            (TypeDefinition::Function(params, ret, body), Some(bspan))
        } else {
            match ret {
                crate::syntax::TypeFnReturn::Type(_) => {
                    (TypeDefinition::BuiltinFunction(params, ret), None)
                }
                crate::syntax::TypeFnReturn::Nominal | crate::syntax::TypeFnReturn::Sum => {
                    match rep_vis {
                        crate::syntax::RepVisibility::Sub if self.kind == FileKind::Interface => (
                            TypeDefinition::BuiltinFunction(params, ret),
                            rep_vis_span.or(Some(name.span)),
                        ),
                        crate::syntax::RepVisibility::Package => {
                            return Err(self.error(
                                Code::E0120,
                                rep_vis_span.unwrap_or(name.span),
                                "bodyless sealed type function must use 'sub', not 'pkg'",
                            ));
                        }
                        _ => {
                            return Err(self.error(
                                Code::E0120,
                                self.current().span,
                                "type function returning 'type nom' or 'type sum' requires a '{ ... }' body",
                            ));
                        }
                    }
                }
            }
        };
        Ok(TypeDecl {
            name,
            kind,
            rep_vis,
            rep_vis_span,
            is_linear,
            generics: Vec::new(),
            definition,
            body_span,
        })
    }

    fn parse_type_fn_return(
        &mut self,
    ) -> Result<(
        crate::syntax::TypeFnReturn,
        TypeKind,
        crate::syntax::RepVisibility,
        Option<Span>,
        bool,
    )> {
        let is_linear_type = self.current().kind == Kind::Ident(IdentKind::Value)
            && self.text() == "linear"
            && self.next_text() == "type";
        let starts_nom_or_sum_return = if is_linear_type {
            true
        } else if self.is("type") {
            let mut look = self.lookahead();
            look.advance();
            if look
                .current()
                .is_some_and(|t| t.kind == Kind::LParen && t.tight_left)
            {
                true
            } else {
                look.current().is_some_and(|t| {
                    t.kind == Kind::Ident(IdentKind::Value)
                        && matches!(self.next_text(), "nom" | "sum")
                })
            }
        } else {
            false
        };
        if !starts_nom_or_sum_return {
            let ret = self.ty()?;
            return Ok((
                crate::syntax::TypeFnReturn::Type(ret),
                TypeKind::Alias,
                crate::syntax::RepVisibility::Transparent,
                None,
                false,
            ));
        }
        let is_linear = if is_linear_type {
            self.bump();
            true
        } else {
            false
        };
        self.require("type")?;
        let (rep_vis, rep_vis_span) = self.parse_decl_rep_vis("type")?;
        if self.current().kind == Kind::Ident(IdentKind::Value) && self.text() == "nom" {
            self.bump();
            Ok((
                crate::syntax::TypeFnReturn::Nominal,
                TypeKind::Nominal,
                rep_vis,
                rep_vis_span,
                is_linear,
            ))
        } else if self.current().kind == Kind::Ident(IdentKind::Value) && self.text() == "sum" {
            self.bump();
            Ok((
                crate::syntax::TypeFnReturn::Sum,
                TypeKind::Alias,
                rep_vis,
                rep_vis_span,
                is_linear,
            ))
        } else {
            Err(self.error(
                Code::E0120,
                self.current().span,
                "expected 'nom' or 'sum' in nominal/sum type function return",
            ))
        }
    }

    fn nominal_type_decl(
        &mut self,
        is_linear: bool,
        rep_vis: crate::syntax::RepVisibility,
        rep_vis_span: Option<Span>,
    ) -> Result<TypeDecl> {
        if self.tight("(") || matches!(self.text(), "sub" | "pkg") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "place '(sub)'/'(pkg)' right after 'type', e.g. 'type(sub) nom Name(...)'",
            ));
        }
        let name = self.name(Some(Word::Pascal), false)?;
        let generics = self.generics()?;
        let (kind, definition, body_span) = if matches!(self.text(), "sub" | "pkg") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "place '(sub)'/'(pkg)' right after 'type', e.g. 'type(sub) nom Name(...)'",
            ));
        } else if self.tight("(") {
            let body_start = self.current().span;
            let (kind, _, def, bspan) =
                self.parse_nominal_payload(body_start, rep_vis, is_linear)?;
            (kind, def, bspan)
        } else if self.is("|>") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                if rep_vis.is_sealed() {
                    "bodyless sealed types cannot carry static invariants"
                } else {
                    "unit types cannot carry static invariants"
                },
            ));
        } else if matches!(self.current().kind, Kind::Newline | Kind::Eof)
            || matches!(self.text(), ";" | "}")
        {
            match rep_vis {
                crate::syntax::RepVisibility::Transparent => {
                    (TypeKind::Nominal, TypeDefinition::Unit, None)
                }
                crate::syntax::RepVisibility::Sub => {
                    let full_span = rep_vis_span.unwrap_or(name.span);
                    if self.kind != FileKind::Interface {
                        return Err(self.error(
                            Code::E0120,
                            full_span,
                            "bodyless sealed 'sub' nominal type declarations are only permitted in interface files",
                        ));
                    }
                    (TypeKind::Nominal, TypeDefinition::Sealed, Some(full_span))
                }
                crate::syntax::RepVisibility::Package => {
                    return Err(self.error(
                        Code::E0120,
                        rep_vis_span.unwrap_or(name.span),
                        "bodyless sealed nominal type must use 'sub', not 'pkg'",
                    ));
                }
            }
        } else {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "nominal type representations require tight parentheses, e.g. 'type nom Name(Underlying)' or 'type(sub) nom Name(.{ ... })'",
            ));
        };
        Ok(TypeDecl {
            name,
            kind,
            rep_vis,
            rep_vis_span,
            is_linear,
            generics,
            definition,
            body_span,
        })
    }

    fn sum_type_decl(
        &mut self,
        is_linear: bool,
        rep_vis: crate::syntax::RepVisibility,
        rep_vis_span: Option<Span>,
    ) -> Result<TypeDecl> {
        if self.tight("(") || matches!(self.text(), "sub" | "pkg") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "place '(sub)'/'(pkg)' right after 'type', e.g. 'type(sub) sum Name { ... }'",
            ));
        }
        let name = self.name(Some(Word::Pascal), false)?;
        let generics = self.generics()?;
        if matches!(self.text(), "sub" | "pkg") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "place '(sub)'/'(pkg)' right after 'type', e.g. 'type(sub) sum Name { ... }'",
            ));
        }
        let body_start = self.current().span;
        self.open("{", "}", Layout::Block)?;
        let mut variants = Vec::new();
        self.separators();
        while !self.is("}") {
            if self.is("macro") {
                self.macro_insertion(
                    crate::macro_syntax::MacroPosition::Variants,
                    body_start,
                    variants.len(),
                )?;
            } else {
                let variant = self.parse_sum_variant(true)?;
                variants.push(variant);
            }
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
        Ok(TypeDecl {
            name,
            kind: TypeKind::Alias,
            rep_vis,
            rep_vis_span,
            is_linear,
            generics,
            definition: TypeDefinition::Sum(variants),
            body_span: Some(sum_body_span),
        })
    }

    pub(in crate::parser) fn parse_sum_variant(&mut self, allow_gadt: bool) -> Result<Variant> {
        let attrs = self.attributes()?;
        if self.eat("..") {
            Ok(Variant::Spread(self.ty()?))
        } else {
            let name = self.name(Some(Word::Pascal), false)?;
            let payload = self.parse_sum_variant_payload()?;
            let result = if allow_gadt {
                self.continue_lines(|rest| rest.first().is_some_and(|t| t.kind == Kind::Arrow));
                if self.eat("->") {
                    self.skip_lines();
                    if matches!(
                        self.current().kind,
                        Kind::Keyword(Kw::Ref | Kw::Mut | Kw::New | Kw::Via)
                    ) || self.at_glue(Kind::Caret, Kind::Keyword(Kw::Mut))
                    {
                        return Err(self.error(
                            Code::E0120,
                            self.current().span,
                            "GADT variant result cannot carry an access mode",
                        ));
                    }
                    Some(self.ty()?)
                } else {
                    None
                }
            } else if self.is("->") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "GADT variant result annotations are not allowed inside '<sum { ... }>'",
                ));
            } else {
                None
            };
            Ok(Variant::Constructor {
                name,
                payload,
                result,
                attrs,
            })
        }
    }

    pub(in crate::parser) fn parse_sum_variant_payload(
        &mut self,
    ) -> Result<Option<Vec<(Storage, crate::syntax::TypeId)>>> {
        let payload = if self.tight("(") {
            let opening = self.open("(", ")", Layout::List)?;
            let mut fields = self.list(")", |p| {
                let storage = p.storage(false)?;
                let ty = p.ty()?;
                Ok((storage, ty))
            })?;
            if fields.is_empty() {
                fields.push((
                    Storage::default(),
                    self.ast
                        .add_ty(opening.join(self.last), crate::syntax::Type::Unit),
                ));
            }
            Some(fields)
        } else {
            None
        };
        if matches!(self.text(), "@" | "&") {
            return Err(self.error(
                Code::E0613,
                self.current().span,
                "variant payload cannot have effect or state clauses",
            ));
        }
        Ok(payload)
    }

    fn parse_nominal_payload(
        &mut self,
        body_start: lang_source::span::Span,
        rep_vis: crate::syntax::RepVisibility,
        is_linear: bool,
    ) -> Result<(
        TypeKind,
        crate::syntax::RepVisibility,
        TypeDefinition,
        Option<lang_source::span::Span>,
    )> {
        let opening = self.open("(", ")", Layout::List)?;
        self.skip_lines();
        if matches!(self.text(), "sub" | "pkg") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "place '(sub)'/'(pkg)' right after 'type', e.g. 'type(sub) nom Name(...)'",
            ));
        }
        let mut elements = self.list(")", |p| {
            if matches!(p.text(), "@" | "&") {
                return Err(p.error(
                    Code::E0613,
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
                    Code::E0613,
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
        let paren_span = opening.join(self.last);
        let ty = match elements.len() {
            0 => {
                return Err(self.error(
                    Code::E0120,
                    paren_span,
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
                for &(_, _, elem_ty) in &elements {
                    if let crate::syntax::Type::Record { fields, .. } = &self.ast.ty(elem_ty).value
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
                    .add_ty(paren_span, crate::syntax::Type::Tuple(tuple))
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
        let ty = self.parse_refined_type_slot(Some(ty))?.unwrap_or(ty);
        if is_linear && let Some(span) = pipe_span {
            return Err(self.error(
                Code::E0120,
                span,
                "linear types cannot carry static invariants",
            ));
        }
        let full_body_span = body_start.join(self.last);
        Ok((
            TypeKind::Nominal,
            rep_vis,
            TypeDefinition::Data(ty),
            Some(full_body_span),
        ))
    }

    fn data_type_definition(&mut self) -> Result<TypeDefinition> {
        if matches!(self.text(), "@" | "&") {
            return Err(self.error(
                Code::E0613,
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
        if !matches!(tok.kind, Kind::Ident(IdentKind::Value | IdentKind::Pascal)) {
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

    fn parse_with_clause(
        &mut self,
        at_span: lang_source::span::Span,
        with_effects: &mut Vec<crate::syntax::Path>,
        with_effect_spans: &mut Vec<lang_source::span::Span>,
    ) -> Result<()> {
        let with_span = self.bump().span;
        if !self.tight("(") {
            return Err(self.error(
                Code::E0120,
                at_span.join(with_span),
                "expected '(' after '@with', e.g. '@with(Io::Console)'",
            ));
        }
        self.open("(", ")", Layout::List)?;
        let items = self.list(")", |p| p.path(Angle::Type, true))?;
        if items.is_empty() {
            return Err(self.error(
                Code::E0120,
                at_span.join(self.last),
                "empty '@with()' clause; expected one or more effect names",
            ));
        }
        for item in items {
            let item_text = self
                .file
                .text()
                .get(item.span.start..item.span.end)
                .unwrap_or("")
                .trim();
            if with_effects.iter().any(|existing| {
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
                    format!("duplicate entry '{item_text}' in '@with(...)'"),
                ));
            }
            with_effect_spans.push(item.span);
            with_effects.push(item);
        }
        Ok(())
    }

    fn effect(&mut self) -> Result<StmtKind> {
        self.require("eff")?;
        let (rep_vis, _) = self.parse_decl_rep_vis("eff")?;
        let name = self.name(Some(Word::Pascal), false)?;
        let generics = self.generics()?;
        if matches!(self.text(), "sub" | "pkg") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "place '(sub)'/'(pkg)' right after 'eff', e.g. 'eff(sub) Name { ... }' or 'eff(pkg) Name'",
            ));
        }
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
                    "effect aliases cannot be sealed with 'sub' or 'pkg'",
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
                if !matches!(tok.kind, Kind::Ident(IdentKind::Value | IdentKind::Pascal)) {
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
            let write_mode = self.parse_fn_write_mode()?;
            let function = self.function(false, true, false, write_mode, None)?;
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
        if self.current().kind != Kind::StringStart {
            return Err(self.error(
                Code::E0120,
                self.current().span,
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

    fn ffi_block(&mut self) -> Result<StmtKind> {
        let ffi_span = self.require("ffi")?.span;
        if !self.tight("(") {
            return Err(self.error(
                Code::E0120,
                ffi_span.join(self.current().span),
                "expected tightly attached '(' after 'ffi', e.g. 'ffi(c) Name { ... }' or 'ffi(js: \"./host.mjs\") Name { ... }'",
            ));
        }
        self.open("(", ")", Layout::List)?;
        self.skip_lines();
        if self.is(")") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "expected foreign target inside 'ffi(...)'",
            ));
        }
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
        self.skip_lines();
        let module_override = if self.eat(":") {
            self.skip_lines();
            let (spec, spec_span) = self.parse_plain_string_spec("foreign module specifier")?;
            if target.len() == 1 && target.first().is_some_and(|t| t.value == "c") {
                return Err(self.error(
                    Code::E0120,
                    spec_span,
                    "target 'c' does not accept a string module specifier",
                ));
            }
            Some((spec, spec_span))
        } else if matches!(
            self.current().kind,
            Kind::StringStart | Kind::RawString | Kind::Bytes | Kind::RawBytes
        ) {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "expected ':' before foreign module specifier, e.g. 'ffi(js: \"./host.mjs\") Name'",
            ));
        } else {
            None
        };
        self.skip_lines();
        self.close(")")?;
        if self.is("as") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "unexpected 'as' after 'ffi(...)'; write 'ffi(target) Name { ... }' directly",
            ));
        }
        let name = self.name(Some(Word::Pascal), false)?;
        let opening = self.open("{", "}", Layout::Block)?;
        let mut items = Vec::new();
        self.separators();
        while !self.is("}") {
            if self.is("macro") {
                self.macro_insertion(
                    crate::macro_syntax::MacroPosition::ForeignFunctions,
                    opening,
                    items.len(),
                )?;
                if !self.separators() {
                    break;
                }
                continue;
            }
            let start = self.current().span;
            let attrs = self.attributes()?;
            if self.eat("pub") || self.eat("pkg") {
                return Err(self.error(
                    Code::E0120,
                    start,
                    "visibility modifier belongs on the 'ffi' header, not on inner functions",
                ));
            }
            if self.is("meta") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "'meta fn' is not allowed inside an 'ffi' block",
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
        let write_mode = self.parse_fn_write_mode()?;
        let fn_span = self.require("fn")?.span;
        let name = self.name(Some(Word::Value), false)?;
        if name.value == "main" {
            return Err(self.error(
                Code::E0904,
                fn_span,
                "main cannot be declared inside an 'ffi' block",
            ));
        }
        let generics = self.generics()?;
        if !generics.is_empty() {
            return Err(self.error(
                Code::E0120,
                name.span,
                "generic parameters are not allowed on 'ffi' functions",
            ));
        }
        let mut signature = self.signature(true, false, false)?;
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
                "'ffi' functions cannot have a body",
            ));
        }
        Ok(Function {
            name,
            is_meta: false,
            is_with: false,
            write_mode,
            generics,
            signature,
            helpers,
            body: None,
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
                self.name(None, true)?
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
            self.pattern(false)?
        };
        let (ty, guard_pipe_span) = if self.eat(":") {
            self.skip_lines();
            let base = self.type_union(false)?;
            let pipe_span = self.is("|>").then(|| self.current().span);
            let ty = self.parse_refined_type_slot(Some(base))?;
            (ty, pipe_span)
        } else {
            let pipe_span = self.is("|>").then(|| self.current().span);
            let ty = self.parse_refined_type_slot(None)?;
            (ty, pipe_span)
        };
        if let Some(first_span) = guard_pipe_span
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

    pub(super) fn import(&mut self) -> Result<Import> {
        let span = self.require("use")?.span;
        let mut file = None;
        let mut modules = Vec::new();
        if self.next_text() == "/"
            || ((self.is("pkg") || matches!(self.current().kind, Kind::Ident(IdentKind::Value)))
                && self.next_text() != "=")
        {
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
