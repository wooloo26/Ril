use std::collections::{BTreeMap, HashSet};

use lang_access::Analysis;
use lang_hir::{DefinitionId, DefinitionKind, Intrinsic, Program};
use lang_source::span::{FileId, SourceFile, Span};
use lang_syntax::{
    lexer::{
        self, ContextualTypeModifier, IdentKind, Kind, KwSemanticRole, SigilModifier, Token,
        Trivia, TriviaKind, contextual_type_modifier_at, sigil_modifier_at,
    },
    macro_syntax::MacroExpression,
    syntax::{Ast, Expr, Member, Pattern, StmtKind, Type},
};
use lang_ty::TypedProgram;
use serde_json::{Value, json};

use crate::{analysis::LspState, protocol::uri_to_logical_path};

pub(crate) const TOKEN_TYPES: &[&str] = &[
    "namespace",     // 0
    "type",          // 1
    "typeParameter", // 2
    "function",      // 3
    "parameter",     // 4
    "variable",      // 5
    "property",      // 6
    "enumMember",    // 7
    "macro",         // 8 (macro declarations and calls, @io, @Eff, eff decls)
    "keyword",       // 9
    "modifier",      // 10 (mut, ^mut, ref, new, via, pub, pkg, meta, linear, &...)
    "comment",       // 11
    "string",        // 12
    "number",        // 13
    "operator",      // 14
];

pub(crate) const TOKEN_MODIFIERS: &[&str] = &[
    "declaration",    // bit 0 (1)
    "readonly",       // bit 1 (2)
    "modification",   // bit 2 (4)
    "defaultLibrary", // bit 3 (8)
    "documentation",  // bit 4 (16)
    "panic",          // bit 5 (32)
    "abort",          // bit 6 (64)
    "diverge",        // bit 7 (128)
];

const TT_NAMESPACE: u32 = 0;
const TT_TYPE: u32 = 1;
const TT_TYPE_PARAM: u32 = 2;
const TT_FUNCTION: u32 = 3;
const TT_PARAMETER: u32 = 4;
const TT_VARIABLE: u32 = 5;
const TT_PROPERTY: u32 = 6;
const TT_ENUM_MEMBER: u32 = 7;
const TT_MACRO: u32 = 8;
const TT_KEYWORD: u32 = 9;
const TT_MODIFIER: u32 = 10;
const TT_COMMENT: u32 = 11;
const TT_STRING: u32 = 12;
const TT_NUMBER: u32 = 13;
const TT_OPERATOR: u32 = 14;

const MOD_DECLARATION: u32 = 1 << 0;
const MOD_READONLY: u32 = 1 << 1;
const MOD_MODIFICATION: u32 = 1 << 2;
const MOD_DEFAULT_LIB: u32 = 1 << 3;
const MOD_DOCUMENTATION: u32 = 1 << 4;
const MOD_PANIC: u32 = 1 << 5;
const MOD_ABORT: u32 = 1 << 6;
const MOD_DIVERGE: u32 = 1 << 7;

pub(crate) fn legend_json() -> Value {
    json!({
        "tokenTypes": TOKEN_TYPES,
        "tokenModifiers": TOKEN_MODIFIERS
    })
}

#[derive(Clone, Copy, Debug)]
struct RawToken {
    start: usize,
    end: usize,
    token_type: u32,
    modifiers: u32,
}

pub(crate) fn semantic_tokens_full(state: &mut LspState, params: &Value) -> Value {
    let Some(uri) = params.pointer("/textDocument/uri").and_then(Value::as_str) else {
        return json!({ "data": [] });
    };
    let Some(live_text) = state.documents.get(uri).cloned() else {
        return json!({ "data": [] });
    };
    let logical = uri_to_logical_path(uri);
    let Ok(live_source) =
        SourceFile::from_bytes(FileId::from_path(&logical), logical, live_text.as_bytes())
    else {
        return json!({ "data": [] });
    };

    // Only overlay HIR/AST semantic tokens when the cached `TypedProgram` matches `live_text`
    // byte-for-byte; otherwise fall back cleanly to the live lexer+trivia pass (zero stale drift).
    let data = if let Some((ws, typed, analysis)) = state.best_analysis(uri)
        && let Some(file) = typed.hir.files().find(|f| f.path == ws.entry_logical)
        && file.original().source_text() == live_text
    {
        compute_tokens_for_file(&typed, analysis.as_deref(), file.id, &live_source)
    } else {
        compute_lexical_tokens_only(&live_source)
    };
    json!({ "data": data })
}

fn compute_lexical_tokens_only(source: &SourceFile) -> Vec<u32> {
    let text = source.text();
    let lexed = lexer::lex_with_recovery(source);
    let mut tokens_by_start: BTreeMap<usize, RawToken> = BTreeMap::new();
    if lexed.tokens.iter().any(|token| {
        matches!(
            token.kind,
            Kind::Keyword(lexer::Kw::Macro | lexer::Kw::Quote | lexer::Kw::Meta)
        )
    }) {
        let kind = lang_syntax::parser::infer_file_kind(source, &lexed.tokens);
        let parsed = lang_syntax::parser::parse_with_recovery(source, &lexed.tokens, kind);
        collect_macro_roles(&parsed.ast, source, &mut tokens_by_start);
    }
    collect_lexical_tokens(text, &lexed.tokens, &lexed.trivia, &mut tokens_by_start);
    encode_tokens(text, &tokens_by_start)
}

fn collect_macro_roles(tree: &Ast, source: &SourceFile, tokens: &mut BTreeMap<usize, RawToken>) {
    lang_syntax::parser::visit_macro_syntax(source, tree, |nested, _| {
        collect_macro_group_roles(nested, source.text(), tokens);
    });
}

fn collect_macro_group_roles(tree: &Ast, text: &str, tokens: &mut BTreeMap<usize, RawToken>) {
    for statement in tree.statements() {
        if let StmtKind::Macro(definition) = &statement.value.kind {
            insert_token(
                tokens,
                text,
                definition.name.span,
                TT_MACRO,
                MOD_DECLARATION,
            );
            for parameter in &definition.parameters {
                insert_token(
                    tokens,
                    text,
                    parameter.name.span,
                    TT_PARAMETER,
                    MOD_DECLARATION,
                );
            }
            for generic in &definition.generics {
                insert_token(
                    tokens,
                    text,
                    generic.name.span,
                    TT_TYPE_PARAM,
                    MOD_DECLARATION,
                );
            }
        }
    }
    for expression in tree.expressions() {
        let Some(path) = crate::macros::call_path(&expression.value) else {
            continue;
        };
        if let Some((name, namespaces)) = path.segments.split_last() {
            for namespace in namespaces {
                insert_token(tokens, text, namespace.name.span, TT_NAMESPACE, 0);
            }
            insert_token(tokens, text, name.name.span, TT_MACRO, 0);
        }
        if let Expr::Macro(expression) = &expression.value
            && let MacroExpression::Call(call) = expression.as_ref()
        {
            for argument in &call.arguments {
                if let Some(quote) = argument.quote {
                    insert_token(tokens, text, quote, TT_MODIFIER, 0);
                }
            }
        }
    }
}

pub(crate) fn compute_tokens_for_file(
    typed: &TypedProgram,
    analysis: Option<&Analysis>,
    file_id: FileId,
    live_source: &SourceFile,
) -> Vec<u32> {
    let hir = &typed.hir;
    let file = hir.file(file_id);
    let text = file.source_text();

    let mut param_defs: HashSet<DefinitionId> = HashSet::new();
    let mut mutable_defs: HashSet<DefinitionId> = HashSet::new();
    let mut tokens_by_start: BTreeMap<usize, RawToken> = BTreeMap::new();

    // Layer 1 (highest priority): AST structural roles & HIR semantic declarations/resolutions.
    collect_ast_roles(
        hir,
        file,
        &mut param_defs,
        &mut mutable_defs,
        &mut tokens_by_start,
    );

    // 1a. All declarations in this file.
    for (def_id, def) in hir.definitions() {
        if def.name.span.file != file_id || def.name.value == "_" {
            continue;
        }
        let Some((tt, mut mods)) =
            classify_definition(hir, analysis, def_id, &param_defs, &mutable_defs)
        else {
            continue;
        };
        mods |= MOD_DECLARATION;
        insert_token(&mut tokens_by_start, text, def.name.span, tt, mods);
    }

    // 1b. Single-segment resolved references first (so `Shape` in `Shape::Rect` stays `type`
    // and `Eff` in `Eff::op` stays `macro` before multi-segment fallback runs).
    let mut multi_segment_refs: Vec<(Span, lang_hir::Resolution)> = Vec::new();
    for (&span, &res) in hir.resolutions() {
        if span.file != file_id {
            continue;
        }
        let Some(slice) = text.get(span.start..span.end) else {
            continue;
        };
        if slice.is_empty() || slice.contains('\n') {
            continue;
        }
        if slice.contains("::") {
            multi_segment_refs.push((span, res));
            continue;
        }
        if let Some((tt, mods)) =
            classify_resolution(hir, analysis, res, &param_defs, &mutable_defs)
        {
            insert_token(&mut tokens_by_start, text, span, tt, mods);
        }
    }

    // 1c. Multi-segment resolved paths: highlight the trailing member segment.
    for (span, res) in multi_segment_refs {
        let Some(slice) = text.get(span.start..span.end) else {
            continue;
        };
        if let Some(colon_idx) = slice.rfind("::") {
            let tail_start = span.start + colon_idx + 2;
            let tail_span = Span::new(file_id, tail_start, span.end);
            if let Some((tt, mods)) =
                classify_resolution(hir, analysis, res, &param_defs, &mutable_defs)
            {
                insert_token(&mut tokens_by_start, text, tail_span, tt, mods);
            }
        }
    }

    // Only project real tokens. A template-generated name can refer to an
    // entire invocation, which must stay available to the original AST.
    let text = live_source.text();
    if !std::ptr::eq(file, file.original()) {
        let expanded = std::mem::take(&mut tokens_by_start);
        for token in expanded.into_values() {
            let span = Span::new(file_id, token.start, token.end);
            if let Some(authored) = file.authored_source_span(span) {
                insert_token(
                    &mut tokens_by_start,
                    text,
                    authored,
                    token.token_type,
                    token.modifiers,
                );
            }
        }
    }
    collect_macro_roles(&file.original().ast, live_source, &mut tokens_by_start);
    // Calls exposed only after expanding a template can still have a real
    // identifier in the authored body. Do not classify arbitrary DSL words.
    let original = file.original().tokens();
    for trace in file.macro_expansions() {
        let span = trace.reference;
        // Anonymous blocks point at the keyword, which has no callee role.
        if span.file == file_id
            && text.get(span.start..span.end) == trace.path.rsplit("::").next()
            && original
                .get(original.partition_point(|token| token.span.start < span.start))
                .is_some_and(|token| token.span == span && matches!(token.kind, Kind::Ident(_)))
        {
            insert_token(&mut tokens_by_start, text, span, TT_MACRO, 0);
        }
    }

    // Layer 2 (lexical fill): exact `lang-syntax` lexer tokens & trivia (comments, strings,
    // interpolations, numbers, keywords, modifiers, @effects, &state clauses, operators).
    let lexed = lexer::lex_with_recovery(live_source);
    collect_lexical_tokens(text, &lexed.tokens, &lexed.trivia, &mut tokens_by_start);

    encode_tokens(text, &tokens_by_start)
}

fn classify_resolution(
    hir: &Program,
    analysis: Option<&Analysis>,
    res: lang_hir::Resolution,
    param_defs: &HashSet<DefinitionId>,
    mutable_defs: &HashSet<DefinitionId>,
) -> Option<(u32, u32)> {
    match res {
        lang_hir::Resolution::Definition(def_id) => {
            classify_definition(hir, analysis, def_id, param_defs, mutable_defs)
        }
        lang_hir::Resolution::Module(_) => Some((TT_NAMESPACE, 0)),
        lang_hir::Resolution::TypeAndModule(def_id, _) => {
            classify_definition(hir, analysis, def_id, param_defs, mutable_defs)
        }
    }
}

fn collect_lexical_tokens(
    text: &str,
    tokens: &[Token],
    trivia: &[Trivia],
    tokens_by_start: &mut BTreeMap<usize, RawToken>,
) {
    // 1. Comments & doc-comment fenced example preservation.
    collect_comment_tokens(text, trivia, tokens_by_start);

    // 2. Lexer tokens in exact token order.
    let len = tokens.len();
    let mut i = 0usize;
    while i < len {
        let Some(tok) = tokens.get(i) else {
            break;
        };
        let tok_txt = text.get(tok.span.start..tok.span.end).unwrap_or("");

        match tok.kind {
            Kind::Bool => {
                insert_token(tokens_by_start, text, tok.span, TT_KEYWORD, MOD_READONLY);
            }
            Kind::Keyword(kw) => {
                let (tt, mods) = match kw.semantic_role() {
                    KwSemanticRole::Declaration => (TT_KEYWORD, MOD_DECLARATION),
                    KwSemanticRole::Modifier => (TT_MODIFIER, 0),
                    KwSemanticRole::Keyword => (TT_KEYWORD, 0),
                };
                insert_token(tokens_by_start, text, tok.span, tt, mods);
            }
            Kind::Primitive(_) => {
                insert_token(tokens_by_start, text, tok.span, TT_TYPE, MOD_DEFAULT_LIB);
            }
            Kind::Ident(IdentKind::Value) => {
                // Contextual `linear` modifier before `type`, contextual `nom`/`sum` after `type[(sub|pkg)]`,
                // or contextual `sum` before `{` in `<sum { ... }>`.
                let is_contextual_type_kind = (matches!(tok_txt, "nom" | "sum")
                    && (i >= 1
                        && tokens
                            .get(i - 1)
                            .is_some_and(|t| t.kind == Kind::Keyword(lexer::Kw::Type))
                        || i >= 4
                            && tokens
                                .get(i - 4)
                                .is_some_and(|t| t.kind == Kind::Keyword(lexer::Kw::Type))
                            && tokens
                                .get(i - 3)
                                .is_some_and(|t| t.kind == Kind::LParen && t.tight_left)
                            && tokens.get(i - 1).is_some_and(|t| t.kind == Kind::RParen)))
                    || (tok_txt == "sum"
                        && tokens.get(i + 1).is_some_and(|t| t.kind == Kind::LBrace));
                if is_contextual_type_kind
                    || matches!(
                        contextual_type_modifier_at(tokens, text, i),
                        Some(ContextualTypeModifier::Linear)
                    )
                {
                    insert_token(tokens_by_start, text, tok.span, TT_MODIFIER, 0);
                }
            }
            Kind::Ident(IdentKind::Pascal) => {
                if tok_txt == "Super" {
                    insert_token(tokens_by_start, text, tok.span, TT_NAMESPACE, 0);
                }
            }
            Kind::Int | Kind::Float => {
                insert_token(tokens_by_start, text, tok.span, TT_NUMBER, 0);
            }
            Kind::StringStart => {
                // If unterminated on this line, color to EOL so syntax-broken strings still look right.
                let has_end_same_line = tokens.get(i + 1..).is_some_and(|rest| {
                    for next in rest {
                        if next.kind == Kind::Newline {
                            return false;
                        }
                        if next.kind == Kind::StringEnd {
                            return true;
                        }
                    }
                    false
                });
                if has_end_same_line {
                    insert_token(tokens_by_start, text, tok.span, TT_STRING, 0);
                } else {
                    let line_end = text
                        .get(tok.span.start..)
                        .and_then(|s| s.find('\n'))
                        .map_or(text.len(), |rel| tok.span.start + rel);
                    insert_token(
                        tokens_by_start,
                        text,
                        Span::new(tok.span.file, tok.span.start, line_end),
                        TT_STRING,
                        0,
                    );
                }
            }
            Kind::StringChunk
            | Kind::StringEnd
            | Kind::RawString
            | Kind::Bytes
            | Kind::RawBytes
            | Kind::Char => {
                insert_token(tokens_by_start, text, tok.span, TT_STRING, 0);
            }
            Kind::InterpolationStart | Kind::InterpolationEnd => {
                insert_token(tokens_by_start, text, tok.span, TT_OPERATOR, 0);
            }
            kind if kind.is_punctuation() => {
                if let Some((sigil, count)) = sigil_modifier_at(tokens, text, i) {
                    let last = tokens.get(i + count - 1).copied().unwrap_or(*tok);
                    let merged = Span::new(tok.span.file, tok.span.start, last.span.end);
                    match sigil {
                        SigilModifier::SharedMut
                        | SigilModifier::StateUp
                        | SigilModifier::StateDetach
                        | SigilModifier::StateEnv
                        | SigilModifier::StateNo => {
                            insert_token(tokens_by_start, text, merged, TT_MODIFIER, 0);
                        }
                        SigilModifier::EffectIo
                        | SigilModifier::EffectCtl
                        | SigilModifier::EffectBehavior
                        | SigilModifier::RecurDiverge
                        | SigilModifier::NoBehavior => {
                            insert_token(tokens_by_start, text, merged, TT_MACRO, MOD_DEFAULT_LIB);
                        }
                        SigilModifier::EffectAndState => {
                            insert_token(tokens_by_start, text, tok.span, TT_MACRO, 0);
                            insert_token(tokens_by_start, text, last.span, TT_MODIFIER, 0);
                        }
                    }
                    i += count;
                    continue;
                }
                if kind == Kind::At {
                    // For `@Eff` / `@Mod::Eff` / `@&up` / bare `@`, color `@` alone as `macro`
                    // so HIR colors `Mod` as `namespace` and `Eff` as `macro` with zero span overlap.
                    insert_token(tokens_by_start, text, tok.span, TT_MACRO, 0);
                } else if kind.is_operator_highlight() {
                    insert_token(tokens_by_start, text, tok.span, TT_OPERATOR, 0);
                }
            }
            _ => {}
        }
        i += 1;
    }
}

fn collect_comment_tokens(
    text: &str,
    trivia: &[Trivia],
    tokens_by_start: &mut BTreeMap<usize, RawToken>,
) {
    let mut in_doc_fence = false;
    for tr in trivia {
        if tr.kind != TriviaKind::LineComment {
            continue;
        }
        let Some(slice) = text.get(tr.span.start..tr.span.end) else {
            continue;
        };
        let body = slice.strip_prefix("--").unwrap_or("").trim();
        if !in_doc_fence {
            if body.starts_with("```ril") {
                in_doc_fence = true;
                insert_token(
                    tokens_by_start,
                    text,
                    tr.span,
                    TT_COMMENT,
                    MOD_DOCUMENTATION,
                );
            } else {
                insert_token(tokens_by_start, text, tr.span, TT_COMMENT, 0);
            }
        } else if body == "```" {
            in_doc_fence = false;
            insert_token(
                tokens_by_start,
                text,
                tr.span,
                TT_COMMENT,
                MOD_DOCUMENTATION,
            );
        } else {
            // Inside a `-- ```ril` doc example: only tag the leading `--` as comment so
            // TextMate's embedded `source.ril` highlighting stays visible on the example body.
            let prefix_end = (tr.span.start + 2).min(tr.span.end);
            insert_token(
                tokens_by_start,
                text,
                Span::new(tr.span.file, tr.span.start, prefix_end),
                TT_COMMENT,
                MOD_DOCUMENTATION,
            );
        }
    }
}

fn collect_ast_roles(
    hir: &Program,
    file: &lang_hir::File,
    param_defs: &mut HashSet<DefinitionId>,
    mutable_defs: &mut HashSet<DefinitionId>,
    tokens_by_start: &mut BTreeMap<usize, RawToken>,
) {
    let file_id = file.id;
    let text = file.source_text();

    let mut def_by_span: BTreeMap<(usize, usize), DefinitionId> = BTreeMap::new();
    for (id, def) in hir.definitions() {
        if def.name.span.file == file_id {
            def_by_span.insert((def.name.span.start, def.name.span.end), id);
        }
    }

    // Track ALL mutable/shared/var pattern bindings (bindings, destructuring, recur, if let, match).
    for pat in file.ast.patterns() {
        match &pat.value {
            Pattern::Binding(storage, name) => {
                if (storage.variable
                    || matches!(
                        storage.mode,
                        lang_syntax::syntax::Mode::Mut | lang_syntax::syntax::Mode::Shared
                    ))
                    && let Some(&id) = def_by_span.get(&(name.span.start, name.span.end))
                {
                    mutable_defs.insert(id);
                }
            }
            Pattern::Record { fields, .. } => {
                for f in fields {
                    if f.name.span.file == file_id {
                        if f.pattern.is_some() {
                            insert_token(tokens_by_start, text, f.name.span, TT_PROPERTY, 0);
                        } else if (f.storage.variable
                            || matches!(
                                f.storage.mode,
                                lang_syntax::syntax::Mode::Mut | lang_syntax::syntax::Mode::Shared
                            ))
                            && let Some(&id) =
                                def_by_span.get(&(f.name.span.start, f.name.span.end))
                        {
                            mutable_defs.insert(id);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    for stmt in file.ast.statements() {
        match &stmt.value.kind {
            StmtKind::Function(fun) => {
                for param in &fun.signature.params {
                    if let Some(name) = &param.name
                        && let Some(&id) = def_by_span.get(&(name.span.start, name.span.end))
                    {
                        param_defs.insert(id);
                        if matches!(
                            param.mode,
                            lang_syntax::syntax::Mode::Mut | lang_syntax::syntax::Mode::Shared
                        ) {
                            mutable_defs.insert(id);
                        }
                    }
                }
            }
            StmtKind::Import(imp) => {
                if let Some(file_segs) = &imp.file {
                    for seg in file_segs {
                        if seg.span.file == file_id {
                            insert_token(tokens_by_start, text, seg.span, TT_NAMESPACE, 0);
                        }
                    }
                }
                for seg in &imp.modules {
                    if seg.span.file == file_id {
                        insert_token(tokens_by_start, text, seg.span, TT_NAMESPACE, 0);
                    }
                }
            }
            StmtKind::ForeignUse { target, .. } => {
                for seg in target {
                    if seg.span.file == file_id {
                        insert_token(tokens_by_start, text, seg.span, TT_NAMESPACE, 0);
                    }
                }
            }
            _ => {}
        }
    }

    for expr in file.ast.expressions() {
        match &expr.value {
            Expr::Derive { draft, .. } => {
                if draft.value != "_"
                    && let Some(&id) = def_by_span.get(&(draft.span.start, draft.span.end))
                {
                    mutable_defs.insert(id);
                }
            }
            Expr::Closure { params, .. } => {
                for param in params {
                    if let Some(name) = &param.name
                        && let Some(&id) = def_by_span.get(&(name.span.start, name.span.end))
                    {
                        param_defs.insert(id);
                        if matches!(
                            param.mode,
                            lang_syntax::syntax::Mode::Mut | lang_syntax::syntax::Mode::Shared
                        ) {
                            mutable_defs.insert(id);
                        }
                    }
                }
            }
            Expr::Member {
                member: Member::Name(name),
                ..
            } => {
                if name.span.file == file_id {
                    insert_token(tokens_by_start, text, name.span, TT_PROPERTY, 0);
                }
            }
            Expr::Accessor(steps) => {
                for step in steps {
                    if let (_, lang_syntax::syntax::AccessorStep::Member(Member::Name(name))) = step
                        && name.span.file == file_id
                    {
                        insert_token(tokens_by_start, text, name.span, TT_PROPERTY, 0);
                    }
                }
            }
            Expr::Record { fields, .. } => {
                for f in fields {
                    if f.name.span.file == file_id && f.explicit_value().is_some() {
                        insert_token(tokens_by_start, text, f.name.span, TT_PROPERTY, 0);
                    }
                }
            }
            Expr::Call { args, .. } | Expr::Wrap { args, .. } | Expr::TailJump { args, .. } => {
                for arg in args {
                    if let Some(name) = &arg.name
                        && name.span.file == file_id
                    {
                        insert_token(tokens_by_start, text, name.span, TT_PARAMETER, 0);
                    }
                }
            }
            _ => {}
        }
    }

    for ty_node in file.ast.types_iter() {
        match &ty_node.value {
            Type::Record { fields, .. } => {
                for f in fields {
                    if f.name.span.file == file_id {
                        insert_token(
                            tokens_by_start,
                            text,
                            f.name.span,
                            TT_PROPERTY,
                            MOD_DECLARATION,
                        );
                    }
                }
            }
            Type::Project {
                field: Member::Name(name),
                ..
            } if name.span.file == file_id => {
                insert_token(tokens_by_start, text, name.span, TT_PROPERTY, 0);
            }
            _ => {}
        }
    }
}

fn behavior_modifiers(analysis: Option<&Analysis>, def_id: DefinitionId) -> u32 {
    let Some(beh) = analysis.and_then(|a| a.behavior.summaries.get(&def_id)) else {
        return 0;
    };
    let mut mods = 0;
    if beh.may_panic {
        mods |= MOD_PANIC;
    }
    if beh.may_abort {
        mods |= MOD_ABORT;
    }
    if beh.may_diverge {
        mods |= MOD_DIVERGE;
    }
    mods
}

fn classify_definition(
    hir: &Program,
    analysis: Option<&Analysis>,
    def_id: DefinitionId,
    param_defs: &HashSet<DefinitionId>,
    mutable_defs: &HashSet<DefinitionId>,
) -> Option<(u32, u32)> {
    let def = hir.definition(def_id);
    let is_std =
        def.name.span.file == FileId::BUILTIN || hir.is_embedded_stdlib_file(def.name.span.file);
    let std_mod = if is_std { MOD_DEFAULT_LIB } else { 0 };

    match def.kind {
        DefinitionKind::Function => {
            Some((TT_FUNCTION, std_mod | behavior_modifiers(analysis, def_id)))
        }
        DefinitionKind::Primitive(_) => {
            let first_upper = def
                .name
                .value
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_uppercase());
            if first_upper || lexer::PRIMITIVES.contains(&def.name.value.as_str()) {
                Some((TT_TYPE, MOD_DEFAULT_LIB))
            } else {
                let mut mods = MOD_DEFAULT_LIB | behavior_modifiers(analysis, def_id);
                if matches!(hir.intrinsic(def_id), Some(Intrinsic::Panic)) {
                    mods |= MOD_PANIC;
                }
                Some((TT_FUNCTION, mods))
            }
        }
        DefinitionKind::Type | DefinitionKind::Sum(_) => Some((TT_TYPE, std_mod)),
        DefinitionKind::Variant(_) => Some((TT_ENUM_MEMBER, MOD_READONLY | std_mod)),
        DefinitionKind::Namespace(_) => Some((TT_NAMESPACE, std_mod)),
        DefinitionKind::Effect(_) | DefinitionKind::EffectAlias => Some((TT_MACRO, std_mod)),
        DefinitionKind::Generic => Some((TT_TYPE_PARAM, 0)),
        DefinitionKind::Constant => Some((TT_VARIABLE, MOD_READONLY | std_mod)),
        DefinitionKind::Local => {
            if param_defs.contains(&def_id) {
                let mut m = 0;
                if mutable_defs.contains(&def_id) {
                    m |= MOD_MODIFICATION;
                }
                Some((TT_PARAMETER, m))
            } else {
                let m = if mutable_defs.contains(&def_id) {
                    MOD_MODIFICATION
                } else {
                    0
                };
                Some((TT_VARIABLE, m))
            }
        }
    }
}

/// Inserts a token span into `map`, splitting multiline spans (e.g. raw strings) per line and
/// skipping any sub-span that overlaps an already-inserted higher-priority token.
fn insert_token(
    map: &mut BTreeMap<usize, RawToken>,
    text: &str,
    span: Span,
    token_type: u32,
    modifiers: u32,
) {
    if span.start >= span.end || span.end > text.len() {
        return;
    }
    let Some(slice) = text.get(span.start..span.end) else {
        return;
    };
    if !slice.contains('\n') {
        insert_if_unoccupied(map, span.start, span.end, token_type, modifiers);
        return;
    }
    let mut line_start = span.start;
    for segment in slice.split('\n') {
        let seg_trimmed = segment.strip_suffix('\r').unwrap_or(segment);
        if !seg_trimmed.is_empty() {
            let seg_end = line_start + seg_trimmed.len();
            insert_if_unoccupied(map, line_start, seg_end, token_type, modifiers);
        }
        line_start += segment.len() + 1;
    }
}

fn insert_if_unoccupied(
    map: &mut BTreeMap<usize, RawToken>,
    start: usize,
    end: usize,
    token_type: u32,
    modifiers: u32,
) {
    if start >= end {
        return;
    }
    if let Some((_, prev)) = map.range(..=start).next_back()
        && prev.end > start
    {
        return;
    }
    if let Some((&next_start, _)) = map.range(start..end).next()
        && next_start < end
    {
        return;
    }
    map.insert(
        start,
        RawToken {
            start,
            end,
            token_type,
            modifiers,
        },
    );
}

/// Delta-encodes sorted non-overlapping single-line tokens in O(N) using UTF-16 code units.
fn encode_tokens(text: &str, tokens_by_start: &BTreeMap<usize, RawToken>) -> Vec<u32> {
    let mut data = Vec::with_capacity(tokens_by_start.len() * 5);
    let mut cursor_byte = 0usize;
    let mut cursor_line = 0u32;
    let mut cursor_col = 0u32;
    let mut prev_line = 0u32;
    let mut prev_col = 0u32;

    for tok in tokens_by_start.values() {
        if tok.start < cursor_byte || tok.end > text.len() {
            continue;
        }
        if let Some(gap) = text.get(cursor_byte..tok.start) {
            for ch in gap.chars() {
                if ch == '\n' {
                    cursor_line += 1;
                    cursor_col = 0;
                } else {
                    cursor_col += ch.len_utf16() as u32;
                }
            }
            cursor_byte = tok.start;
        }
        let Some(slice) = text.get(tok.start..tok.end) else {
            continue;
        };
        let utf16_len: u32 = slice.chars().map(|c| c.len_utf16() as u32).sum();
        if utf16_len == 0 {
            continue;
        }
        let delta_line = cursor_line.saturating_sub(prev_line);
        let delta_start = if delta_line == 0 {
            cursor_col.saturating_sub(prev_col)
        } else {
            cursor_col
        };
        data.push(delta_line);
        data.push(delta_start);
        data.push(utf16_len);
        data.push(tok.token_type);
        data.push(tok.modifiers);
        prev_line = cursor_line;
        prev_col = cursor_col;
    }
    data
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use lang_source::span::{FileId, SourceFile};
    use lang_syntax::lexer;

    use super::{
        TOKEN_TYPES, TT_COMMENT, TT_KEYWORD, TT_MACRO, TT_MODIFIER, TT_NUMBER, TT_OPERATOR,
        TT_STRING, compute_lexical_tokens_only,
    };

    fn decode(text: &str, data: &[u32]) -> Vec<(u32, u32, u32, u32, u32, String)> {
        let lines: Vec<&str> = text.split('\n').collect();
        let mut out = Vec::new();
        let mut line = 0u32;
        let mut col = 0u32;
        for chunk in data.chunks_exact(5) {
            let dl = chunk.first().copied().unwrap_or(0);
            let ds = chunk.get(1).copied().unwrap_or(0);
            let len = chunk.get(2).copied().unwrap_or(0);
            let tt = chunk.get(3).copied().unwrap_or(0);
            let mods = chunk.get(4).copied().unwrap_or(0);
            line += dl;
            col = if dl == 0 { col + ds } else { ds };
            let line_str = lines.get(line as usize).copied().unwrap_or("");
            let mut u16_pos = 0u32;
            let mut byte_start = line_str.len();
            let mut byte_end = line_str.len();
            for (b, ch) in line_str.char_indices() {
                if u16_pos == col {
                    byte_start = b;
                }
                u16_pos += ch.len_utf16() as u32;
                if u16_pos == col + len {
                    byte_end = b + ch.len_utf8();
                    break;
                }
            }
            let slice = line_str.get(byte_start..byte_end).unwrap_or("").to_owned();
            out.push((line, col, len, tt, mods, slice));
        }
        out
    }

    #[test]
    fn templates_are_highlighted_before_their_first_use() -> Result<(), String> {
        let text = "quote fn identity(value: int) -> int { value }\n\
                    meta fn make(value: quote<int>) -> quote<int> { quote { quote[value] } }";
        let source = SourceFile::from_bytes(FileId(1), "pkg/template.ril".into(), text.as_bytes())
            .map_err(|error| error.to_string())?;
        let tokens = decode(text, &compute_lexical_tokens_only(&source));
        for name in ["identity", "make"] {
            assert!(tokens.iter().any(|token| token.3 == TT_MACRO
                && token.4 == super::MOD_DECLARATION
                && token.5 == name));
        }
        Ok(())
    }

    #[test]
    fn macro_tokens_distinguish_calls_from_ordinary_names_and_domain_words() -> Result<(), String> {
        let text = "quote fn select(item: quote<int>) -> int { quote[item] }\n\
                    fn select(item: int) -> int { item }\n\
                    fn demo() -> int { macro(select(quote(select(7))) { select }) }\n\
                    macro(select) fn generated() -> int { select }\n\
                    fn block() -> int { macro { let item = select(7); select(item) { select } } }\n\
                    fn piped() -> int { macro { select(7) |> select() } }\n\
                    fn quoted() -> int { macro { quote(select(7)) } }";
        let source =
            SourceFile::from_bytes(FileId(1), PathBuf::from("pkg/test.ril"), text.as_bytes())
                .map_err(|error| error.to_string())?;
        let tokens = decode(text, &compute_lexical_tokens_only(&source));
        let names = tokens
            .iter()
            .filter(|token| token.3 == TT_MACRO && token.5 == "select")
            .map(|token| (token.0, token.4))
            .collect::<Vec<_>>();
        assert_eq!(
            names,
            [(0, super::MOD_DECLARATION), (2, 0), (3, 0), (4, 0), (5, 0)]
        );
        assert!(
            tokens
                .iter()
                .any(|token| token.3 == TT_MODIFIER && token.5 == "quote")
        );
        assert!(
            tokens
                .iter()
                .any(|token| token.3 == super::TT_PARAMETER && token.5 == "item")
        );
        Ok(())
    }

    #[test]
    fn lexical_fallback_covers_comments_multiline_strings_effects_modifiers_and_utf16() {
        let src_text = concat!(
            "-- 中文注释 π\n",
            "-- ```ril\n",
            "-- let example = 42\n",
            "-- ```\n",
            "pub linear type(sub) nom Box(int)\n",
            "pub ^mut fn f(mut x: int, ^mut y: int) @io &detach &env -> str {\n",
            "    let s = #\"line1\n",
            "line2\"#\n",
            "    \"hi {x + 1}\"\n",
            "}\n",
        );
        let source = SourceFile::from_bytes(
            FileId(1),
            PathBuf::from("pkg/test.ril"),
            src_text.as_bytes(),
        )
        .expect("source");
        let data = compute_lexical_tokens_only(&source);
        let decoded = decode(src_text, &data);

        // 1. Regular comment is highlighted with UTF-16 length.
        assert!(
            decoded
                .iter()
                .any(|t| t.0 == 0 && t.3 == TT_COMMENT && t.5 == "-- 中文注释 π"),
            "missing CJK comment: {decoded:?}"
        );
        // 2. Inside `-- ```ril` fence, only leading `--` gets comment token (body left for embedded grammar).
        assert!(
            decoded
                .iter()
                .any(|t| t.0 == 2 && t.3 == TT_COMMENT && t.5 == "--"),
            "expected only `--` inside doc fence: {decoded:?}"
        );
        assert!(
            !decoded
                .iter()
                .any(|t| t.0 == 2 && t.5.contains("let example")),
            "doc fence body must not be overridden by comment semantic token: {decoded:?}"
        );
        // 3. Contextual `linear` before `type` is a modifier; `type` is keyword; `nom` is modifier.
        assert!(
            decoded
                .iter()
                .any(|t| t.3 == TT_MODIFIER && t.5 == "linear")
        );
        assert!(decoded.iter().any(|t| t.3 == TT_KEYWORD && t.5 == "type"));
        assert!(decoded.iter().any(|t| t.3 == TT_MODIFIER && t.5 == "nom"));
        // 4. `^mut`, `@io`, `&detach` are cleanly classified.
        assert!(decoded.iter().any(|t| t.3 == TT_MODIFIER && t.5 == "^mut"));
        assert!(decoded.iter().any(|t| t.3 == TT_MACRO && t.5 == "@io"));
        assert!(
            decoded
                .iter()
                .any(|t| t.3 == TT_MODIFIER && t.5 == "&detach")
        );
        assert!(decoded.iter().any(|t| t.3 == TT_MODIFIER && t.5 == "&env"));
        // 5. Multiline raw string emits per-line `string` tokens.
        assert!(
            decoded
                .iter()
                .any(|t| t.0 == 6 && t.3 == TT_STRING && t.5 == "#\"line1"),
            "missing multiline raw string line 1: {decoded:?}"
        );
        assert!(
            decoded
                .iter()
                .any(|t| t.0 == 7 && t.3 == TT_STRING && t.5 == "line2\"#"),
            "missing multiline raw string line 2: {decoded:?}"
        );
        // 6. Interpolation delimiters and inner expr are highlighted separately from string chunks.
        assert!(
            decoded
                .iter()
                .any(|t| t.0 == 8 && t.3 == TT_OPERATOR && t.5 == "{")
        );
        assert!(
            decoded
                .iter()
                .any(|t| t.0 == 8 && t.3 == TT_NUMBER && t.5 == "1")
        );
        assert!(
            decoded
                .iter()
                .any(|t| t.0 == 8 && t.3 == TT_OPERATOR && t.5 == "}")
        );
        // 7. Legend preserves indices 0..=8 for backward stability.
        assert_eq!(TOKEN_TYPES.get(4), Some(&"parameter"));
    }

    #[test]
    fn tmlanguage_keyword_and_primitive_fallback_stays_in_sync_with_lexer() {
        let tm_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("editors/vscode/syntaxes/ril.tmLanguage.json");
        let text = std::fs::read_to_string(&tm_path).expect("read ril.tmLanguage.json");
        let json: serde_json::Value =
            serde_json::from_str(&text).expect("ril.tmLanguage.json must be valid JSON");
        let patterns = json
            .get("repository")
            .and_then(|r| r.get("keywords"))
            .and_then(|k| k.get("patterns"))
            .and_then(|p| p.as_array())
            .expect("repository.keywords.patterns array");

        let mut tm_words = std::collections::BTreeSet::new();
        for pat in patterns {
            let Some(regex) = pat.get("match").and_then(|m| m.as_str()) else {
                continue;
            };
            for tok in regex.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
                if !tok.is_empty()
                    && tok
                        .chars()
                        .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit())
                {
                    tm_words.insert(tok.to_string());
                }
            }
        }

        for &kw in lexer::KEYWORDS {
            assert!(
                tm_words.contains(kw),
                "lexer keyword `{kw}` missing from slim ril.tmLanguage.json #keywords fallback"
            );
        }
        for &prim in lexer::PRIMITIVES {
            assert!(
                tm_words.contains(prim),
                "lexer primitive `{prim}` missing from slim ril.tmLanguage.json #keywords fallback"
            );
        }
    }

    #[test]
    fn shared_lexer_helpers_highlight_linear_and_at_amp_up() {
        let text = concat!(
            "pub linear type(pkg) nom Handle(int)\n",
            "let linear = 1\n",
            "type Cb = fn() @&up -> ()\n",
            "pub type(sub) sum Flag { A; B }\n",
            "let sum = 2\n",
            "let nom = 3\n",
        );
        let src = SourceFile::from_bytes(FileId(99), PathBuf::from("pkg/mod.ril"), text.as_bytes())
            .expect("source");
        let data = compute_lexical_tokens_only(&src);
        let decoded = decode(text, &data);
        assert!(
            decoded
                .iter()
                .any(|t| t.0 == 0 && t.3 == TT_MODIFIER && t.5 == "linear")
        );
        assert!(
            decoded
                .iter()
                .any(|t| t.0 == 0 && t.3 == TT_MODIFIER && t.5 == "nom")
        );
        // Ordinary identifier `let linear = 1` must not highlight `linear` as a modifier.
        assert!(
            !decoded
                .iter()
                .any(|t| t.0 == 1 && t.3 == TT_MODIFIER && t.5 == "linear")
        );
        // Contextual `sum` after `type(sub)` is a modifier; ordinary `let sum = 2` / `let nom = 3` are not.
        assert!(
            decoded
                .iter()
                .any(|t| t.0 == 3 && t.3 == TT_MODIFIER && t.5 == "sum")
        );
        assert!(
            !decoded
                .iter()
                .any(|t| t.0 == 4 && t.3 == TT_MODIFIER && t.5 == "sum")
        );
        assert!(
            !decoded
                .iter()
                .any(|t| t.0 == 5 && t.3 == TT_MODIFIER && t.5 == "nom")
        );
        // `@&up` highlights `@` as macro and `&up` as a single merged modifier.
        assert!(
            decoded
                .iter()
                .any(|t| t.0 == 2 && t.3 == TT_MACRO && t.5 == "@")
        );
        assert!(
            decoded
                .iter()
                .any(|t| t.0 == 2 && t.3 == TT_MODIFIER && t.5 == "&up")
        );
    }

    #[test]
    fn highlights_at_ctl_as_macro_and_treats_bare_ctl_as_identifier() {
        let text = concat!(
            "let ctl = 1\n",
            "eff E { fn op() @ctl -> () }\n",
            "fn f() -> () { with @ctl E::op = \\k -> Ctl::resume(k); E::op() }\n",
        );
        let src =
            SourceFile::from_bytes(FileId(100), PathBuf::from("pkg/ctl.ril"), text.as_bytes())
                .expect("source");
        let data = compute_lexical_tokens_only(&src);
        let decoded = decode(text, &data);
        // Bare `ctl` in `let ctl = 1` is an ordinary identifier, never keyword/modifier/macro.
        assert!(
            !decoded.iter().any(|t| {
                t.0 == 0 && t.5 == "ctl" && matches!(t.3, TT_KEYWORD | TT_MODIFIER | TT_MACRO)
            }),
            "bare `ctl` should not be highlighted as keyword/modifier/macro: {decoded:?}"
        );
        // `@ctl` in `eff` op and `with @ctl` highlights as defaultLibrary macro.
        assert!(
            decoded.iter().any(|t| {
                t.0 == 1 && t.3 == TT_MACRO && t.4 == super::MOD_DEFAULT_LIB && t.5 == "@ctl"
            }),
            "missing @ctl macro token on eff op: {decoded:?}"
        );
        assert!(
            decoded.iter().any(|t| {
                t.0 == 2 && t.3 == TT_MACRO && t.4 == super::MOD_DEFAULT_LIB && t.5 == "@ctl"
            }),
            "missing @ctl macro token on with handler: {decoded:?}"
        );
    }
}
