#![forbid(unsafe_code)]
#![deny(clippy::indexing_slicing)]

//! Read-only static linter (`ril lint`) for Ril.
//!
//! Operates strictly over existing frontend/sema artifacts (`SourceMap`, `Ast`, `hir::Program`,
//! `TypedProgram`, `Analysis`) without repeating spec-normative `E0xxx` compiler checks.
//! Emits [`LintDiagnostic`] items with structured [`lang_source::fix::Fix`] edits consumed by
//! `ril fix` and `ril lsp`.

pub mod config;
pub mod directive;
pub mod passes;
pub mod registry;
mod render;

use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    sync::Arc,
};

use lang_access::Analysis;
use lang_hir as hir;
use lang_source::{
    diag::SecondaryLabel,
    fix::{DiagnosticTag, Fix},
    span::{FileId, SourceMap, Span},
};
use lang_syntax::{
    lexer::{self, Token, Trivia},
    parser::{self, FileKind},
    syntax::Ast,
};
use lang_ty::TypedProgram;
use serde::{Deserialize, Serialize};

pub use config::{
    CliOverride, CliTarget, LintCategory, LintConfig, LintLevel, LintOptions, ProofPlacement,
};
pub use registry::{ALL_LINTS, LintDescriptor, LintStage, find_rule};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct LintDiagnostic {
    pub rule: String,
    pub category: LintCategory,
    pub level: LintLevel,
    pub primary: Span,
    pub message: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub labels: Vec<SecondaryLabel>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub help: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub tags: Vec<DiagnosticTag>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fixes: Vec<Fix>,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct LintReport {
    pub diagnostics: Vec<LintDiagnostic>,
    pub warning_count: usize,
    pub deny_count: usize,
}

impl LintReport {
    pub fn has_denied(&self) -> bool {
        self.deny_count > 0
    }
}

pub struct SyntaxFileData {
    pub tokens: Arc<Vec<Token>>,
    pub trivia: Arc<Vec<Trivia>>,
    pub ast: Arc<Ast>,
}

struct RawFinding {
    rule: &'static LintDescriptor,
    primary: Span,
    message: String,
    labels: Vec<SecondaryLabel>,
    notes: Vec<String>,
    help: Vec<String>,
    tags: Vec<DiagnosticTag>,
    fixes: Vec<Fix>,
}

pub struct LintContext<'a> {
    pub sources: &'a SourceMap,
    pub config: &'a LintConfig,
    pub target_files: &'a BTreeSet<FileId>,
    pub syntax_files: &'a BTreeMap<FileId, SyntaxFileData>,
    pub hir: Option<&'a hir::Program>,
    pub typed: Option<&'a TypedProgram>,
    pub analysis: Option<&'a Analysis>,
    max_stage: registry::LintStage,
    pruned_meta_spans: BTreeMap<FileId, Vec<Span>>,
    directives: BTreeMap<FileId, directive::FileDirectives>,
    def_refs: HashMap<hir::DefinitionId, Vec<Span>>,
    raw_findings: Vec<RawFinding>,
}

impl<'a> LintContext<'a> {
    pub fn report(
        &mut self,
        rule: &'static LintDescriptor,
        span: Span,
        message: impl Into<String>,
    ) -> FindingBuilder<'_, 'a> {
        let idx = self.raw_findings.len();
        self.raw_findings.push(RawFinding {
            rule,
            primary: span,
            message: message.into(),
            labels: Vec::new(),
            notes: Vec::new(),
            help: Vec::new(),
            tags: rule.tags.to_vec(),
            fixes: Vec::new(),
        });
        FindingBuilder { ctx: self, idx }
    }

    /// Returns true if `rule` could fire (either enabled by config/CLI or targeted by an inline `expect`).
    pub fn may_fire(&self, rule: &'static LintDescriptor) -> bool {
        if self.config.effective_level(rule, false) != LintLevel::Allow {
            return true;
        }
        self.directives.values().any(|fd| {
            fd.directives.iter().any(|d| {
                d.action == directive::DirectiveAction::Expect
                    && d.targets.iter().any(|t| t.matches(rule))
            })
        })
    }

    pub fn is_target_file(&self, file: FileId) -> bool {
        self.target_files.contains(&file)
    }

    /// All spans across the program that resolve to `def` (built once per lint run in O(R)).
    pub fn def_refs(&self, def: hir::DefinitionId) -> &[Span] {
        self.def_refs.get(&def).map_or(&[], Vec::as_slice)
    }

    pub fn source_text(&self, file: FileId) -> &'a str {
        self.sources.get(file).map_or("", |f| f.text())
    }

    pub fn slice(&self, span: Span) -> &'a str {
        self.source_text(span.file)
            .get(span.start..span.end)
            .unwrap_or("")
    }

    /// True if `span` lies strictly inside an untaken branch of a statically evaluated `meta if`
    /// or `meta match` in `typed`.
    pub fn is_in_pruned_meta_branch(&self, span: Span) -> bool {
        let Some(spans) = self.pruned_meta_spans.get(&span.file) else {
            return false;
        };
        spans
            .iter()
            .any(|ps| span.start >= ps.start && span.end <= ps.end)
    }

    // Syntax findings and lint directives are already in the authored file.
    // Semantic passes operate on the expanded AST. Keep only findings that
    // originate in real source, and only fixes whose edits all map back.
    fn project_semantic_findings(&mut self, start: usize) {
        let Some(program) = self.hir else { return };
        let expanded: BTreeMap<_, _> = program
            .files()
            .filter(|file| !std::ptr::eq(*file, file.original()))
            .map(|file| (file.id, file))
            .collect();
        if expanded.is_empty() {
            return;
        }
        let semantic = self.raw_findings.split_off(start);
        self.raw_findings
            .extend(semantic.into_iter().filter_map(|mut finding| {
                if let Some(file) = expanded.get(&finding.primary.file) {
                    finding.primary = file.authored_source_span(finding.primary)?;
                }
                for label in &mut finding.labels {
                    if let Some(file) = expanded.get(&label.span.file) {
                        label.span = file.authored_span(label.span);
                    }
                }
                finding.fixes.retain_mut(|fix| {
                    fix.edits.iter_mut().all(|edit| {
                        let Some(file) = expanded.get(&edit.span.file) else {
                            return true;
                        };
                        let Some(authored) = file.authored_source_span(edit.span) else {
                            return false;
                        };
                        edit.span = authored;
                        true
                    })
                });
                Some(finding)
            }));
    }

    fn finalize(mut self) -> LintReport {
        // 1. Emit directive parse issues first (e.g. `cannot_suppress_error`, `unknown_lint_rule`).
        let issues: Vec<directive::DirectiveIssue> = self
            .directives
            .values()
            .flat_map(|fd| fd.issues.iter().cloned())
            .collect();
        for issue in issues {
            let mut b = self.report(issue.rule, issue.span, issue.message);
            if let Some(h) = issue.help {
                b = b.with_help(h);
            }
            let _ = b;
        }

        // 2. Resolve inline suppressions and effective levels for every raw finding.
        let mut diagnostics = Vec::new();
        for raw in std::mem::take(&mut self.raw_findings) {
            if !self.target_files.contains(&raw.primary.file) {
                continue;
            }
            let inline_allowed = self
                .directives
                .get_mut(&raw.primary.file)
                .is_some_and(|fd| fd.check_and_mark(raw.rule, raw.primary));
            let level = self.config.effective_level(raw.rule, inline_allowed);
            if level == LintLevel::Allow {
                continue;
            }
            diagnostics.push(LintDiagnostic {
                rule: raw.rule.id.to_owned(),
                category: raw.rule.category,
                level,
                primary: raw.primary,
                message: raw.message,
                labels: raw.labels,
                notes: raw.notes,
                help: raw.help,
                tags: raw.tags,
                fixes: raw.fixes,
            });
        }

        // 3. Emit `unfulfilled_expect` for any `-- lint: expect(...)` that matched 0 findings.
        let unfulfilled: Vec<(Span, String)> = self
            .directives
            .values()
            .flat_map(|fd| fd.directives.iter())
            .filter(|d| d.action == directive::DirectiveAction::Expect && !d.is_fulfilled())
            .map(|d| {
                let names: Vec<String> = d
                    .targets
                    .iter()
                    .map(|t| match t {
                        directive::DirectiveTarget::All => "all".to_owned(),
                        directive::DirectiveTarget::Category(c) => c.as_str().to_owned(),
                        directive::DirectiveTarget::Rule(r) => r.clone(),
                    })
                    .collect();
                (
                    d.span,
                    format!(
                        "`expect({})` was not fulfilled by any lint finding",
                        names.join(", ")
                    ),
                )
            })
            .collect();

        for (span, msg) in unfulfilled {
            let level = self
                .config
                .effective_level(&registry::UNFULFILLED_EXPECT, false);
            if level != LintLevel::Allow {
                diagnostics.push(LintDiagnostic {
                    rule: registry::UNFULFILLED_EXPECT.id.to_owned(),
                    category: registry::UNFULFILLED_EXPECT.category,
                    level,
                    primary: span,
                    message: msg,
                    labels: Vec::new(),
                    notes: Vec::new(),
                    help: vec!["remove this stale `expect(...)` directive".to_owned()],
                    tags: Vec::new(),
                    fixes: Vec::new(),
                });
            }
        }

        // 4. Emit `unused_lint_allow` for any active target inside `-- lint: allow(...)` that
        //    did not suppress any finding in its scope.
        let unused_allow_candidates: Vec<(Span, String)> = self
            .directives
            .values()
            .flat_map(|fd| fd.directives.iter())
            .filter(|d| {
                d.action == directive::DirectiveAction::Allow
                    && self.target_files.contains(&d.span.file)
            })
            .flat_map(|d| {
                d.targets
                    .iter()
                    .enumerate()
                    .filter_map(move |(idx, target)| {
                        if d.fulfilled_targets.get(idx).copied().unwrap_or(false) {
                            return None;
                        }
                        if matches!(
                            target,
                            directive::DirectiveTarget::Rule(r) if r == registry::UNUSED_LINT_ALLOW.id
                        ) {
                            return None;
                        }
                        let mut any_active = false;
                        for &rule in registry::ALL_LINTS {
                            if !target.matches(rule) {
                                continue;
                            }
                            if rule.stage > self.max_stage {
                                return None;
                            }
                            if self.config.effective_level(rule, false) != LintLevel::Allow {
                                any_active = true;
                            }
                        }
                        if !any_active {
                            return None;
                        }
                        let name = match target {
                            directive::DirectiveTarget::All => "all".to_owned(),
                            directive::DirectiveTarget::Category(c) => c.as_str().to_owned(),
                            directive::DirectiveTarget::Rule(r) => r.clone(),
                        };
                        Some((d.span, name))
                    })
            })
            .collect();

        for (span, name) in unused_allow_candidates {
            let inline_allowed = self
                .directives
                .get_mut(&span.file)
                .is_some_and(|fd| fd.check_and_mark(&registry::UNUSED_LINT_ALLOW, span));
            let level = self
                .config
                .effective_level(&registry::UNUSED_LINT_ALLOW, inline_allowed);
            if level != LintLevel::Allow {
                diagnostics.push(LintDiagnostic {
                    rule: registry::UNUSED_LINT_ALLOW.id.to_owned(),
                    category: registry::UNUSED_LINT_ALLOW.category,
                    level,
                    primary: span,
                    message: format!(
                        "unused `allow({name})` directive did not suppress any lint finding"
                    ),
                    labels: Vec::new(),
                    notes: Vec::new(),
                    help: vec![format!(
                        "remove `{name}` from this `lint: allow(...)` directive"
                    )],
                    tags: registry::UNUSED_LINT_ALLOW.tags.to_vec(),
                    fixes: Vec::new(),
                });
            }
        }

        // Deterministic sort by (file_id, start, end, rule).
        diagnostics.sort_by(|a, b| {
            (a.primary.file, a.primary.start, a.primary.end, &a.rule).cmp(&(
                b.primary.file,
                b.primary.start,
                b.primary.end,
                &b.rule,
            ))
        });
        diagnostics.dedup_by(|a, b| a.rule == b.rule && a.primary == b.primary);

        let mut warning_count = 0usize;
        let mut deny_count = 0usize;
        for d in &diagnostics {
            match d.level {
                LintLevel::Deny => deny_count += 1,
                LintLevel::Warn => warning_count += 1,
                LintLevel::Allow => {}
            }
        }

        LintReport {
            diagnostics,
            warning_count,
            deny_count,
        }
    }
}

pub struct FindingBuilder<'ctx, 'a> {
    ctx: &'ctx mut LintContext<'a>,
    idx: usize,
}

impl FindingBuilder<'_, '_> {
    pub fn with_label(self, span: Span, message: impl Into<String>) -> Self {
        if let Some(raw) = self.ctx.raw_findings.get_mut(self.idx) {
            raw.labels.push(SecondaryLabel {
                span,
                message: message.into(),
            });
        }
        self
    }

    pub fn with_note(self, note: impl Into<String>) -> Self {
        if let Some(raw) = self.ctx.raw_findings.get_mut(self.idx) {
            raw.notes.push(note.into());
        }
        self
    }

    pub fn with_help(self, help: impl Into<String>) -> Self {
        if let Some(raw) = self.ctx.raw_findings.get_mut(self.idx) {
            raw.help.push(help.into());
        }
        self
    }

    pub fn with_fix(self, fix: Fix) -> Self {
        if let Some(raw) = self.ctx.raw_findings.get_mut(self.idx) {
            raw.fixes.push(fix);
        }
        self
    }
}

fn collect_pruned_meta_spans(typed: &TypedProgram) -> BTreeMap<FileId, Vec<Span>> {
    let mut out: BTreeMap<FileId, Vec<Span>> = BTreeMap::new();
    if typed.staging.meta_if_decisions.is_empty() && typed.staging.meta_match_decisions.is_empty() {
        return out;
    }
    let mut files_needed: BTreeSet<FileId> = BTreeSet::new();
    for s in typed.staging.meta_if_decisions.keys() {
        files_needed.insert(s.file);
    }
    for s in typed.staging.meta_match_decisions.keys() {
        files_needed.insert(s.file);
    }
    for file_id in files_needed {
        let file = typed.hir.file(file_id);
        let entry = out.entry(file_id).or_default();
        fn collect_pruned_match_arms(
            typed: &TypedProgram,
            ast: &lang_syntax::syntax::Ast,
            arms: &[lang_syntax::syntax::MatchArm],
            entry: &mut Vec<Span>,
        ) {
            for arm in arms {
                match arm {
                    lang_syntax::syntax::MatchArm::Case { .. } => {}
                    lang_syntax::syntax::MatchArm::Expansion(
                        lang_syntax::syntax::TemplateExpansion::Each { items: arms, .. },
                    ) => {
                        collect_pruned_match_arms(typed, ast, arms, entry);
                    }
                    lang_syntax::syntax::MatchArm::Expansion(
                        lang_syntax::syntax::TemplateExpansion::Select { yes, no, span, .. },
                    ) => {
                        if let Some(&taken_yes) = typed.staging.meta_if_decisions.get(span) {
                            let pruned = if taken_yes { no } else { yes };
                            for pa in pruned {
                                pa.for_each_expr(&mut |e| entry.push(ast.expr(e).span));
                            }
                            let taken = if taken_yes { yes } else { no };
                            collect_pruned_match_arms(typed, ast, taken, entry);
                        } else {
                            collect_pruned_match_arms(typed, ast, yes, entry);
                            collect_pruned_match_arms(typed, ast, no, entry);
                        }
                    }
                }
            }
        }
        for node in file.ast.expressions() {
            if let Some(&taken_yes) = typed.staging.meta_if_decisions.get(&node.span)
                && let lang_syntax::syntax::Expr::If { yes, no, .. } = node.value
            {
                let pruned = if taken_yes {
                    no.map(|n| file.ast.expr(n).span)
                } else {
                    Some(file.ast.expr(yes).span)
                };
                if let Some(ps) = pruned {
                    entry.push(ps);
                }
            }
            if let lang_syntax::syntax::Expr::Match { arms, .. } = &node.value {
                collect_pruned_match_arms(typed, &file.ast, arms, entry);
            }
            if let Some(&taken_idx) = typed.staging.meta_match_decisions.get(&node.span) {
                match &node.value {
                    lang_syntax::syntax::Expr::Match { arms, .. } => {
                        for (idx, arm) in arms.iter().enumerate() {
                            if idx != taken_idx
                                && let Some((_, _, body)) = arm.as_case()
                            {
                                entry.push(file.ast.expr(body).span);
                            }
                        }
                    }
                    lang_syntax::syntax::Expr::GuardMatch { arms, .. } => {
                        for (idx, arm) in arms.iter().enumerate() {
                            if idx != taken_idx {
                                let body = match arm {
                                    lang_syntax::syntax::GuardArm::Wildcard(b)
                                    | lang_syntax::syntax::GuardArm::Cond { body: b, .. } => *b,
                                };
                                entry.push(file.ast.expr(body).span);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    out
}

/// Runs all applicable lint passes up to the highest available analysis stage.
pub fn run_partial(
    sources: &SourceMap,
    target_files: &BTreeSet<FileId>,
    typed: Option<&TypedProgram>,
    analysis: Option<&Analysis>,
    config: &LintConfig,
) -> LintReport {
    let mut syntax_files = BTreeMap::new();
    let mut directives = BTreeMap::new();

    for &file_id in target_files {
        let Some(source) = sources.get(file_id) else {
            continue;
        };
        let original = typed
            .and_then(|program| program.hir.files().find(|file| file.id == file_id))
            .map(hir::File::original);
        let (tokens, trivia, ast) = if let Some(hir_file) = original
            && let Some(cached_trivia) = hir_file.trivia_arc()
        {
            (
                hir_file.tokens_arc(),
                cached_trivia,
                Arc::clone(&hir_file.ast),
            )
        } else {
            let lexed = lexer::lex_with_recovery(source);
            let ast = if let Some(hir_file) = original {
                Arc::clone(&hir_file.ast)
            } else {
                let kind = parser::infer_file_kind(source, &lexed.tokens);
                Arc::new(parser::parse_with_recovery(source, &lexed.tokens, kind).ast)
            };
            (Arc::new(lexed.tokens), Arc::new(lexed.trivia), ast)
        };
        let parsed_dirs = directive::FileDirectives::parse(source, &tokens, &trivia, &ast);
        directives.insert(file_id, parsed_dirs);
        syntax_files.insert(
            file_id,
            SyntaxFileData {
                tokens,
                trivia,
                ast,
            },
        );
    }

    let pruned_meta_spans = typed.map_or_else(BTreeMap::new, collect_pruned_meta_spans);
    let hir = typed.map(|t| &t.hir);
    let mut def_refs: HashMap<hir::DefinitionId, Vec<Span>> = HashMap::new();
    if let Some(hir) = hir {
        for (&span, &res) in hir.resolutions() {
            if let Some(def) = res.definition() {
                def_refs.entry(def).or_default().push(span);
            }
        }
    }
    let max_stage = if analysis.is_some() {
        registry::LintStage::Access
    } else if typed.is_some() {
        registry::LintStage::Typed
    } else if hir.is_some() {
        registry::LintStage::Hir
    } else {
        registry::LintStage::Syntax
    };
    let mut ctx = LintContext {
        sources,
        config,
        target_files,
        syntax_files: &syntax_files,
        hir,
        typed,
        analysis,
        max_stage,
        pruned_meta_spans,
        directives,
        def_refs,
        raw_findings: Vec::new(),
    };

    passes::run_all(&mut ctx);
    ctx.finalize()
}

/// Convenience helper for linting a single source snippet/file without a package.
pub fn lint_source(
    source: &lang_source::span::SourceFile,
    kind: FileKind,
    config: &LintConfig,
) -> LintReport {
    let mut sources = SourceMap::default();
    let Ok(id) = sources.add_with_id(
        source.id(),
        source.path().to_path_buf(),
        source.text().as_bytes(),
    ) else {
        return LintReport::default();
    };
    let lexed = lexer::lex_with_recovery(source);
    let parsed = parser::parse_with_recovery(source, &lexed.tokens, kind);
    let mut targets = BTreeSet::new();
    targets.insert(id);
    if !lexed.diagnostics.is_empty() || !parsed.diagnostics.is_empty() {
        return run_partial(&sources, &targets, None, None, config);
    }
    let file =
        hir::File::new(source.clone(), kind, parsed.ast, lexed.tokens).with_trivia(lexed.trivia);
    let mut files = vec![file];
    let expansion_errors = lang_ty::prepare_expansions(
        &mut files,
        lang_source::target::CompileTarget::Native,
        None,
        |temporary| lang_ty::lower_partial(temporary, id),
        |program| lang_ty::check_partial(program, None),
    );
    let (hir_prog, hir_diags) = lang_ty::lower_partial(files, id);
    let (typed, ty_diags) = lang_ty::check_partial(hir_prog, None);
    let analysis = if expansion_errors.is_empty() && hir_diags.is_empty() && ty_diags.is_empty() {
        Some(lang_access::check_partial(&typed).0)
    } else {
        None
    };
    run_partial(&sources, &targets, Some(&typed), analysis.as_ref(), config)
}
