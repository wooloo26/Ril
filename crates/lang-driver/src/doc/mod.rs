//! Fast AST-based API documentation generator (`ril doc`).
//!
//! Operates directly on parsed ASTs + leading `--` comments (~5ms across the entire
//! embedded standard library, zero typechecking) unless `--no <profile>` filtering is
//! requested, in which case it lazily queries `Compiler::inspect_stdlib`.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

use lang_source::{
    span::{FileId, SourceFile},
    target::NoProfile,
};
use lang_syntax::{
    doc::{extract_doc_comment, extract_module_doc},
    lexer,
    parser::{self, FileKind},
    syntax::{
        Ast, Import, ImportTarget, Pattern, StmtId, StmtKind, TypeDefinition, TypeKind, Variant,
        Visibility,
    },
};
use serde::Serialize;

use crate::{Compiler, collect_ril_files_checked};

#[derive(Clone, Debug, Default)]
pub struct DocQuery {
    pub search: Option<String>,
    pub symbols: Vec<String>,
    pub include_private: bool,
    pub no_filter: NoProfile,
    pub signatures_only: bool,
    pub expand: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct DocReport {
    pub target: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub no_filter: Vec<&'static str>,
    pub modules: Vec<DocModule>,
}

#[derive(Clone, Debug, Serialize)]
pub struct DocModule {
    pub module: String,
    pub namespace: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub doc: Option<String>,
    pub items: Vec<DocItem>,
}

#[derive(Clone, Debug, Serialize)]
pub struct DocItem {
    pub kind: &'static str,
    pub name: String,
    pub qualified: String,
    pub visibility: &'static str,
    pub signature: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub doc: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub gc_class: Option<&'static str>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub effects: Vec<String>,
}

#[derive(Clone, Debug)]
struct StdlibFnMeta {
    gc_class: &'static str,
    effects: Vec<String>,
}

impl DocReport {
    pub fn to_json(&self, pretty: bool) -> String {
        if pretty {
            serde_json::to_string_pretty(self)
        } else {
            serde_json::to_string(self)
        }
        .unwrap_or_else(|err| lang_source::ice!("doc JSON serialization failed: {err}"))
    }

    pub fn to_text(&self, overview: bool, signatures_only: bool) -> String {
        let mut out = String::new();
        if overview {
            out.push_str("# Ril Standard Library (`ril doc std/<module>` for full API)\n\n");
            if let Some(prelude_summary) = render_prelude_overview_block() {
                out.push_str(&prelude_summary);
                out.push('\n');
            }
            for module in &self.modules {
                let summary = module
                    .doc
                    .as_deref()
                    .and_then(|d| d.lines().next())
                    .unwrap_or("");
                let mut fns = 0usize;
                let mut types = 0usize;
                let mut effs = 0usize;
                let mut reexports = 0usize;
                for item in &module.items {
                    match item.kind {
                        "fn" | "meta fn" | "with fn" | "op" => fns += 1,
                        "type" | "type nom" | "type sum" | "type fn" => types += 1,
                        "eff" => effs += 1,
                        "reexport" => reexports += 1,
                        _ => {}
                    }
                }
                let mut counts = Vec::new();
                if types > 0 {
                    counts.push(format!("{types} type"));
                }
                if effs > 0 {
                    counts.push(format!("{effs} eff"));
                }
                if fns > 0 {
                    counts.push(format!("{fns} fn"));
                }
                if reexports > 0 {
                    counts.push(format!("{reexports} reexport"));
                }
                let count_str = if counts.is_empty() {
                    String::new()
                } else {
                    format!(" [{}]", counts.join(", "))
                };
                if summary.is_empty() {
                    out.push_str(&format!(
                        "- {:<16} ({}){count_str}\n",
                        module.module, module.namespace
                    ));
                } else {
                    out.push_str(&format!(
                        "- {:<16} ({}){count_str} — {summary}\n",
                        module.module, module.namespace
                    ));
                }
            }
            return out;
        }

        for (m_idx, module) in self.modules.iter().enumerate() {
            if m_idx > 0 {
                out.push('\n');
            }
            out.push_str(&format!("# {} ({})\n", module.module, module.namespace));
            if !signatures_only && let Some(doc) = &module.doc {
                out.push_str(doc);
                out.push('\n');
            }
            if module.items.is_empty() {
                continue;
            }
            if !signatures_only {
                out.push('\n');
            }
            for item in &module.items {
                let mut meta_tags = Vec::new();
                if signatures_only && item.qualified.matches("::").count() >= 2 {
                    meta_tags.push(item.qualified.clone());
                } else if !signatures_only && item.qualified.matches("::").count() >= 2 {
                    out.push_str(&format!("-- path: {}\n", item.qualified));
                }
                if !signatures_only && let Some(doc) = &item.doc {
                    for line in doc.lines() {
                        if line.is_empty() {
                            out.push_str("--\n");
                        } else {
                            out.push_str("-- ");
                            out.push_str(line);
                            out.push('\n');
                        }
                    }
                }
                if let Some(gc) = item.gc_class {
                    meta_tags.push(gc.to_owned());
                }
                for eff in &item.effects {
                    meta_tags.push(format!("@{eff}"));
                }
                let tag_suffix = if meta_tags.is_empty() {
                    String::new()
                } else {
                    format!("  -- [{}]", meta_tags.join(", "))
                };
                if signatures_only {
                    let compact_sig = compact_signature(&item.signature);
                    out.push_str(&format!("{compact_sig}{tag_suffix}\n"));
                } else {
                    out.push_str(&format!("{}{tag_suffix}\n\n", item.signature));
                }
            }
        }
        out
    }
}

pub fn build_stdlib_doc(
    compiler: &Compiler,
    module: Option<&str>,
    query: &DocQuery,
) -> Result<DocReport, String> {
    let all_specs: Vec<(&'static str, &'static str)> = lang_hir::stdlib_module_specs().collect();
    let selected: Vec<(&'static str, &'static str)> = match module {
        Some(stem) => {
            let Some(&spec) = all_specs.iter().find(|&&(s, _)| s == stem) else {
                return Err(format!("unknown standard library module `std/{stem}`"));
            };
            vec![spec]
        }
        None => all_specs,
    };

    let mut allowed_by_no: Option<BTreeMap<String, StdlibFnMeta>> = None;
    if !query.no_filter.is_empty() {
        let inspected = compiler.inspect_stdlib(module, query.no_filter, &query.symbols)?;
        let mut map = BTreeMap::new();
        for f in inspected.functions {
            map.insert(
                f.sym,
                StdlibFnMeta {
                    gc_class: f.gc_class,
                    effects: f.effects,
                },
            );
        }
        allowed_by_no = Some(map);
    }

    let mut ast_cache = StdlibAstCache::default();
    let mut modules = Vec::new();
    for &(stem, pascal) in &selected {
        let Some(src) = lang_hir::stdlib_source(stem) else {
            continue;
        };
        let mod_name = format!("std/{stem}");
        let mut doc_mod = extract_file_doc(
            &mod_name,
            pascal,
            src,
            FileKind::Module,
            query,
            allowed_by_no.as_ref(),
            &mut ast_cache,
        );
        let has_filters =
            query.search.is_some() || !query.symbols.is_empty() || allowed_by_no.is_some();
        if has_filters && doc_mod.items.is_empty() {
            continue;
        }
        // Keep module doc concise when querying across all stdlib modules with filters.
        if module.is_none() && has_filters {
            doc_mod.doc = None;
        }
        modules.push(doc_mod);
    }

    Ok(DocReport {
        target: module.map_or_else(|| "std".to_owned(), |s| format!("std/{s}")),
        no_filter: query.no_filter.names(),
        modules,
    })
}

pub fn build_path_doc(path: &Path, query: &DocQuery) -> Result<DocReport, String> {
    let manifest_pkg_name = if path.is_dir() {
        let toml_path = path.join("ril.toml");
        fs::read_to_string(&toml_path)
            .ok()
            .and_then(|t| crate::package::parse_manifest(&t).ok())
            .filter(|m| !m.is_stdlib)
            .and_then(|m| m.name)
    } else {
        None
    };
    let (source_root, files): (PathBuf, Vec<PathBuf>) = if path.is_file() {
        (
            path.parent().unwrap_or(path).to_path_buf(),
            vec![path.to_path_buf()],
        )
    } else if path.is_dir() {
        let src_dir = path.join("src");
        let root = if src_dir.is_dir() {
            src_dir
        } else {
            path.to_path_buf()
        };
        let mut all = collect_ril_files_checked(std::slice::from_ref(&root), &[])?;
        all.retain(|p| !lang_hir::is_test_module_path(p));
        (root, all)
    } else {
        return Err(format!("path not found: {}", path.display()));
    };

    let mut pkg_names = BTreeMap::new();
    if let Some(ref name) = manifest_pkg_name {
        pkg_names.insert(name.clone(), name.clone());
    }
    let mut ast_cache = StdlibAstCache::default();
    let mut modules = Vec::new();
    let has_filters = query.search.is_some() || !query.symbols.is_empty();
    for file_path in files {
        let bytes =
            fs::read(&file_path).map_err(|err| format!("read {}: {err}", file_path.display()))?;
        let text = String::from_utf8(bytes)
            .map_err(|err| format!("utf-8 {}: {err}", file_path.display()))?;
        let mod_name = if let Some(ref pkg_name) = manifest_pkg_name
            && let Ok(rel_src) = file_path.strip_prefix(&source_root)
        {
            let logical = Path::new(pkg_name).join(rel_src);
            lang_hir::module_key_with_packages(&logical, &pkg_names)
                .display()
                .to_string()
                .replace('\\', "/")
        } else {
            file_path
                .strip_prefix(path)
                .unwrap_or(&file_path)
                .display()
                .to_string()
                .replace('\\', "/")
        };
        let stem = file_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("module");
        let namespace = to_pascal(stem);
        let doc_mod = extract_file_doc(
            &mod_name,
            &namespace,
            &text,
            FileKind::Module,
            query,
            None,
            &mut ast_cache,
        );
        if has_filters && doc_mod.items.is_empty() {
            continue;
        }
        modules.push(doc_mod);
    }
    if let Some(ref pkg_name) = manifest_pkg_name {
        modules.sort_by(|a, b| {
            let a_root = a.module == *pkg_name;
            let b_root = b.module == *pkg_name;
            b_root.cmp(&a_root).then_with(|| a.module.cmp(&b.module))
        });
    }

    Ok(DocReport {
        target: manifest_pkg_name.unwrap_or_else(|| path.display().to_string()),
        no_filter: query.no_filter.names(),
        modules,
    })
}

#[derive(Default)]
struct StdlibAstCache {
    parsed: BTreeMap<String, (SourceFile, Ast)>,
}

impl StdlibAstCache {
    fn get_or_parse(&mut self, stem: &str) -> Option<&(SourceFile, Ast)> {
        if !self.parsed.contains_key(stem) {
            let raw = lang_hir::stdlib_source(stem)?;
            let mod_name = format!("std/{stem}");
            let source = SourceFile::from_bytes(
                FileId::from_path(Path::new(&mod_name)),
                PathBuf::from(&mod_name),
                raw.as_bytes(),
            )
            .ok()?;
            let lexed = lexer::lex_with_recovery(&source);
            let parsed = parser::parse_with_recovery(&source, &lexed.tokens, FileKind::Module);
            self.parsed.insert(stem.to_owned(), (source, parsed.ast));
        }
        self.parsed.get(stem)
    }
}

fn compact_signature(sig: &str) -> String {
    sig.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect::<Vec<_>>()
        .join(" ")
}

fn render_prelude_overview_block() -> Option<String> {
    let mut cache = StdlibAstCache::default();
    let (_, ast) = cache.get_or_parse("prelude")?;
    let mut modules = Vec::new();
    let mut direct_items = Vec::new();
    for &stmt_id in &ast.items {
        let node = ast.stmt(stmt_id);
        if node.value.visibility != Visibility::Public {
            continue;
        }
        match &node.value.kind {
            StmtKind::Import(imp) => {
                let Some(stem) = stdlib_import_stem(imp) else {
                    continue;
                };
                match &imp.target {
                    ImportTarget::Module(alias) => {
                        let label = alias
                            .as_ref()
                            .map_or_else(|| to_pascal(stem), |a| a.value.clone());
                        modules.push(label);
                    }
                    ImportTarget::Items(items) => {
                        for (orig, alias) in items {
                            direct_items.push(
                                alias
                                    .as_ref()
                                    .map_or_else(|| orig.value.clone(), |a| a.value.clone()),
                            );
                        }
                    }
                    ImportTarget::Glob => {}
                }
            }
            StmtKind::Function(fun) => direct_items.push(fun.name.value.clone()),
            _ => {}
        }
    }
    modules.sort();
    modules.dedup();
    let mut out = String::from(
        "## Prelude (always in scope — `ril doc std/prelude --expand` for full list)\n",
    );
    if !modules.is_empty() {
        out.push_str(&format!("- Modules: {}\n", modules.join(", ")));
    }
    if !direct_items.is_empty() {
        let total = direct_items.len();
        let highlights: Vec<&str> = direct_items
            .iter()
            .filter(|name| {
                matches!(
                    name.as_str(),
                    "clone"
                        | "len"
                        | "panic"
                        | "Option"
                        | "Some"
                        | "None"
                        | "Result"
                        | "Ok"
                        | "Err"
                        | "Ctl"
                        | "Float"
                        | "Set"
                        | "Nat"
                        | "NonEmpty"
                        | "InBounds"
                        | "SameLen"
                        | "NonZero"
                        | "Effect"
                        | "Panic"
                )
            })
            .map(String::as_str)
            .collect();
        let shown = if highlights.is_empty() {
            direct_items
                .iter()
                .take(12)
                .map(String::as_str)
                .collect::<Vec<_>>()
        } else {
            highlights
        };
        let extra = total.saturating_sub(shown.len());
        if extra > 0 {
            out.push_str(&format!(
                "- Values/types/refinements: {}, … (+{extra} more)\n",
                shown.join(", ")
            ));
        } else {
            out.push_str(&format!(
                "- Values/types/refinements: {}\n",
                shown.join(", ")
            ));
        }
    }
    Some(out)
}

fn stdlib_import_stem(imp: &Import) -> Option<&str> {
    let file = imp.file.as_ref()?;
    if file.len() == 2 && file.first()?.value == "std" {
        Some(file.get(1)?.value.as_str())
    } else {
        None
    }
}

fn extract_file_doc(
    module: &str,
    namespace: &str,
    raw_source: &str,
    kind: FileKind,
    query: &DocQuery,
    allowed_by_no: Option<&BTreeMap<String, StdlibFnMeta>>,
    ast_cache: &mut StdlibAstCache,
) -> DocModule {
    let Ok(source) = SourceFile::from_bytes(
        FileId::from_path(Path::new(module)),
        PathBuf::from(module),
        raw_source.as_bytes(),
    ) else {
        return DocModule {
            module: module.to_owned(),
            namespace: namespace.to_owned(),
            doc: None,
            items: Vec::new(),
        };
    };
    let text = source.text();
    let lexed = lexer::lex_with_recovery(&source);
    let parsed = parser::parse_with_recovery(&source, &lexed.tokens, kind);
    let module_doc = extract_module_doc(text);
    let mut items = Vec::new();
    let mut seen_qualified = BTreeSet::new();
    collect_stmt_docs(
        &parsed.ast,
        text,
        &parsed.ast.items,
        namespace,
        false,
        query,
        allowed_by_no,
        ast_cache,
        &mut seen_qualified,
        &mut items,
    );
    DocModule {
        module: module.to_owned(),
        namespace: namespace.to_owned(),
        doc: module_doc,
        items,
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_stmt_docs(
    ast: &Ast,
    text: &str,
    stmts: &[StmtId],
    prefix: &str,
    in_effect: bool,
    query: &DocQuery,
    allowed_by_no: Option<&BTreeMap<String, StdlibFnMeta>>,
    ast_cache: &mut StdlibAstCache,
    seen_qualified: &mut BTreeSet<String>,
    out: &mut Vec<DocItem>,
) {
    for &stmt_id in stmts {
        let node = ast.stmt(stmt_id);
        let stmt = &node.value;
        let visible = in_effect || query.include_private || stmt.visibility == Visibility::Public;
        if !visible {
            continue;
        }
        let vis_str = match stmt.visibility {
            Visibility::Public => "pub",
            Visibility::Package => "pkg",
            Visibility::Private => "private",
        };
        let doc = extract_doc_comment(text, node.span.start, false);

        match &stmt.kind {
            StmtKind::Function(fun) => {
                let kind = if in_effect {
                    "op"
                } else if fun.is_meta {
                    "meta fn"
                } else if fun.is_with {
                    "with fn"
                } else {
                    "fn"
                };
                let qualified = format!("{prefix}::{}", fun.name.value);
                let sig_end = fun
                    .body
                    .map_or(node.span.end, |body| ast.expr(body).span.start);
                let signature = slice_trimmed(text, node.span.start, sig_end);
                let fn_meta = allowed_by_no.and_then(|map| map.get(&qualified));
                if allowed_by_no.is_some() && fn_meta.is_none() {
                    continue;
                }
                let item = DocItem {
                    kind,
                    name: fun.name.value.clone(),
                    qualified: qualified.clone(),
                    visibility: if in_effect { "pub" } else { vis_str },
                    signature,
                    doc,
                    gc_class: fn_meta.map(|m| m.gc_class),
                    effects: fn_meta.map_or_else(Vec::new, |m| m.effects.clone()),
                };
                if matches_query(&item, query) && seen_qualified.insert(qualified) {
                    out.push(item);
                }
            }
            StmtKind::Type(decl) => {
                if allowed_by_no.is_some() {
                    continue;
                }
                let kind = match &decl.definition {
                    TypeDefinition::Function(_, _, _) | TypeDefinition::BuiltinFunction(_, _) => {
                        "type fn"
                    }
                    TypeDefinition::Sum(_) => "type sum",
                    _ if decl.kind == TypeKind::Nominal => "type nom",
                    _ => "type",
                };
                let qualified = format!("{prefix}::{}", decl.name.value);
                let sig_end = match &decl.definition {
                    TypeDefinition::Function(_, _, body) => ast.expr(*body).span.start,
                    _ => node.span.end,
                };
                let signature = slice_trimmed(text, node.span.start, sig_end);
                let item = DocItem {
                    kind,
                    name: decl.name.value.clone(),
                    qualified: qualified.clone(),
                    visibility: vis_str,
                    signature,
                    doc,
                    gc_class: None,
                    effects: Vec::new(),
                };
                if matches_query(&item, query) && seen_qualified.insert(qualified) {
                    out.push(item);
                }
            }
            StmtKind::Effect {
                name, operations, ..
            } => {
                let qualified = format!("{prefix}::{}", name.value);
                if allowed_by_no.is_none() {
                    let header_end = operations
                        .first()
                        .map_or(node.span.end, |&first| ast.stmt(first).span.start);
                    let raw = slice_trimmed(text, node.span.start, header_end);
                    let signature = raw.trim_end_matches('{').trim_end().to_owned();
                    let item = DocItem {
                        kind: "eff",
                        name: name.value.clone(),
                        qualified: qualified.clone(),
                        visibility: vis_str,
                        signature,
                        doc,
                        gc_class: None,
                        effects: Vec::new(),
                    };
                    if matches_query(&item, query) && seen_qualified.insert(qualified.clone()) {
                        out.push(item);
                    }
                }
                collect_stmt_docs(
                    ast,
                    text,
                    operations,
                    &qualified,
                    true,
                    query,
                    allowed_by_no,
                    ast_cache,
                    seen_qualified,
                    out,
                );
            }
            StmtKind::EffectAlias { name, .. } => {
                if allowed_by_no.is_some() {
                    continue;
                }
                let qualified = format!("{prefix}::{}", name.value);
                let signature = slice_trimmed(text, node.span.start, node.span.end);
                let item = DocItem {
                    kind: "eff",
                    name: name.value.clone(),
                    qualified: qualified.clone(),
                    visibility: vis_str,
                    signature,
                    doc,
                    gc_class: None,
                    effects: Vec::new(),
                };
                if matches_query(&item, query) && seen_qualified.insert(qualified) {
                    out.push(item);
                }
            }
            StmtKind::Sub { name, items, .. } => {
                let sub_prefix = format!("{prefix}::{}", name.value);
                collect_stmt_docs(
                    ast,
                    text,
                    items,
                    &sub_prefix,
                    false,
                    query,
                    allowed_by_no,
                    ast_cache,
                    seen_qualified,
                    out,
                );
            }
            StmtKind::ForeignUse { name, items, .. } => {
                let sub_prefix = format!("{prefix}::{}", name.value);
                collect_stmt_docs(
                    ast,
                    text,
                    items,
                    &sub_prefix,
                    false,
                    query,
                    allowed_by_no,
                    ast_cache,
                    seen_qualified,
                    out,
                );
            }
            StmtKind::Binding(binding) => {
                if allowed_by_no.is_some() {
                    continue;
                }
                if let Pattern::Binding(_, name) = &ast.pattern(binding.pattern).value {
                    let qualified = format!("{prefix}::{}", name.value);
                    let signature = slice_trimmed(text, node.span.start, node.span.end);
                    let item = DocItem {
                        kind: "const",
                        name: name.value.clone(),
                        qualified: qualified.clone(),
                        visibility: vis_str,
                        signature,
                        doc,
                        gc_class: None,
                        effects: Vec::new(),
                    };
                    if matches_query(&item, query) && seen_qualified.insert(qualified) {
                        out.push(item);
                    }
                }
            }
            StmtKind::Import(imp) if stmt.visibility == Visibility::Public => {
                if query.expand
                    && let Some(stem) = stdlib_import_stem(imp)
                {
                    let mut visited = BTreeSet::new();
                    expand_stdlib_import(
                        stem,
                        imp,
                        prefix,
                        query,
                        allowed_by_no,
                        ast_cache,
                        &mut visited,
                        0,
                        seen_qualified,
                        out,
                    );
                    continue;
                }
                if allowed_by_no.is_some() {
                    continue;
                }
                let signature = slice_trimmed(text, node.span.start, node.span.end);
                let qualified = format!("{prefix}::{signature}");
                let item = DocItem {
                    kind: "reexport",
                    name: signature.clone(),
                    qualified: qualified.clone(),
                    visibility: vis_str,
                    signature,
                    doc,
                    gc_class: None,
                    effects: Vec::new(),
                };
                if matches_query(&item, query) && seen_qualified.insert(qualified) {
                    out.push(item);
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn expand_stdlib_import(
    stem: &str,
    imp: &Import,
    prefix: &str,
    query: &DocQuery,
    allowed_by_no: Option<&BTreeMap<String, StdlibFnMeta>>,
    ast_cache: &mut StdlibAstCache,
    visited: &mut BTreeSet<(String, String)>,
    depth: usize,
    seen_qualified: &mut BTreeSet<String>,
    out: &mut Vec<DocItem>,
) {
    if depth >= 4 {
        return;
    }
    match &imp.target {
        ImportTarget::Module(alias) => {
            if allowed_by_no.is_some() {
                return;
            }
            let alias_name = alias
                .as_ref()
                .map_or_else(|| to_pascal(stem), |a| a.value.clone());
            let (summary, fn_count, type_count) = ast_cache
                .get_or_parse(stem)
                .map(|(src, ast)| {
                    let doc_line = extract_module_doc(src.text())
                        .and_then(|d| d.lines().next().map(str::to_owned))
                        .unwrap_or_default();
                    let mut fns = 0usize;
                    let mut types = 0usize;
                    for &sid in &ast.items {
                        let st = ast.stmt(sid);
                        if st.value.visibility != Visibility::Public {
                            continue;
                        }
                        match &st.value.kind {
                            StmtKind::Function(_) => fns += 1,
                            StmtKind::Type(_) => types += 1,
                            _ => {}
                        }
                    }
                    (doc_line, fns, types)
                })
                .unwrap_or_default();
            let detail = if summary.is_empty() {
                format!("{fn_count} fn, {type_count} type; `ril doc std/{stem}`")
            } else {
                format!("{summary} ({fn_count} fn, {type_count} type; `ril doc std/{stem}`)")
            };
            let signature = if let Some(a) = alias {
                format!("pub use std/{stem} as {}", a.value)
            } else {
                format!("pub use std/{stem}")
            };
            let qualified = format!("{prefix}::{alias_name}");
            let dedup_key = format!("{prefix}::use:std/{stem}");
            let item = DocItem {
                kind: "reexport",
                name: alias_name,
                qualified,
                visibility: "pub",
                signature,
                doc: Some(detail),
                gc_class: None,
                effects: Vec::new(),
            };
            if matches_query(&item, query) && seen_qualified.insert(dedup_key) {
                out.push(item);
            }
        }
        ImportTarget::Items(entries) => {
            for (orig, alias) in entries {
                let exposed = alias
                    .as_ref()
                    .map_or(orig.value.as_str(), |a| a.value.as_str());
                expand_stdlib_symbol(
                    stem,
                    &orig.value,
                    exposed,
                    prefix,
                    query,
                    allowed_by_no,
                    ast_cache,
                    visited,
                    depth + 1,
                    seen_qualified,
                    out,
                );
            }
        }
        ImportTarget::Glob => {
            let Some((src, ast)) = ast_cache.get_or_parse(stem).cloned() else {
                return;
            };
            collect_stmt_docs(
                &ast,
                src.text(),
                &ast.items,
                prefix,
                false,
                query,
                allowed_by_no,
                ast_cache,
                seen_qualified,
                out,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn expand_stdlib_symbol(
    stem: &str,
    target_name: &str,
    exposed_name: &str,
    prefix: &str,
    query: &DocQuery,
    allowed_by_no: Option<&BTreeMap<String, StdlibFnMeta>>,
    ast_cache: &mut StdlibAstCache,
    visited: &mut BTreeSet<(String, String)>,
    depth: usize,
    seen_qualified: &mut BTreeSet<String>,
    out: &mut Vec<DocItem>,
) {
    if depth >= 4 || !visited.insert((stem.to_owned(), target_name.to_owned())) {
        return;
    }
    let Some((src, ast)) = ast_cache.get_or_parse(stem).cloned() else {
        return;
    };
    let text = src.text();
    let origin_ns = to_pascal(stem);
    for &stmt_id in &ast.items {
        let node = ast.stmt(stmt_id);
        let stmt = &node.value;
        if stmt.visibility != Visibility::Public {
            continue;
        }
        let doc = extract_doc_comment(text, node.span.start, false);
        match &stmt.kind {
            StmtKind::Function(fun) if fun.name.value == target_name => {
                let kind = if fun.is_meta {
                    "meta fn"
                } else if fun.is_with {
                    "with fn"
                } else {
                    "fn"
                };
                let origin_q = format!("{origin_ns}::{}", fun.name.value);
                let qualified = format!("{prefix}::{exposed_name}");
                let fn_meta = allowed_by_no
                    .and_then(|map| map.get(&origin_q).or_else(|| map.get(&qualified)));
                if allowed_by_no.is_some() && fn_meta.is_none() {
                    return;
                }
                let sig_end = fun
                    .body
                    .map_or(node.span.end, |body| ast.expr(body).span.start);
                let signature = slice_trimmed(text, node.span.start, sig_end);
                let item = DocItem {
                    kind,
                    name: exposed_name.to_owned(),
                    qualified: qualified.clone(),
                    visibility: "pub",
                    signature,
                    doc,
                    gc_class: fn_meta.map(|m| m.gc_class),
                    effects: fn_meta.map_or_else(Vec::new, |m| m.effects.clone()),
                };
                if matches_query(&item, query) && seen_qualified.insert(qualified) {
                    out.push(item);
                }
                return;
            }
            StmtKind::Type(decl) if decl.name.value == target_name => {
                if allowed_by_no.is_some() {
                    return;
                }
                let kind = match &decl.definition {
                    TypeDefinition::Function(_, _, _) | TypeDefinition::BuiltinFunction(_, _) => {
                        "type fn"
                    }
                    TypeDefinition::Sum(_) => "type sum",
                    _ if decl.kind == TypeKind::Nominal => "type nom",
                    _ => "type",
                };
                let sig_end = match &decl.definition {
                    TypeDefinition::Function(_, _, body) => ast.expr(*body).span.start,
                    _ => node.span.end,
                };
                let signature = slice_trimmed(text, node.span.start, sig_end);
                let qualified = format!("{prefix}::{exposed_name}");
                let item = DocItem {
                    kind,
                    name: exposed_name.to_owned(),
                    qualified: qualified.clone(),
                    visibility: "pub",
                    signature,
                    doc,
                    gc_class: None,
                    effects: Vec::new(),
                };
                if matches_query(&item, query) && seen_qualified.insert(qualified) {
                    out.push(item);
                }
                return;
            }
            StmtKind::Effect {
                name, operations, ..
            } if name.value == target_name => {
                let qualified = format!("{prefix}::{exposed_name}");
                if allowed_by_no.is_none() {
                    let header_end = operations
                        .first()
                        .map_or(node.span.end, |&first| ast.stmt(first).span.start);
                    let raw = slice_trimmed(text, node.span.start, header_end);
                    let signature = raw.trim_end_matches('{').trim_end().to_owned();
                    let item = DocItem {
                        kind: "eff",
                        name: exposed_name.to_owned(),
                        qualified: qualified.clone(),
                        visibility: "pub",
                        signature,
                        doc,
                        gc_class: None,
                        effects: Vec::new(),
                    };
                    if matches_query(&item, query) && seen_qualified.insert(qualified.clone()) {
                        out.push(item);
                    }
                }
                collect_stmt_docs(
                    &ast,
                    text,
                    operations,
                    &qualified,
                    true,
                    query,
                    allowed_by_no,
                    ast_cache,
                    seen_qualified,
                    out,
                );
                return;
            }
            StmtKind::EffectAlias { name, .. } if name.value == target_name => {
                if allowed_by_no.is_some() {
                    return;
                }
                let qualified = format!("{prefix}::{exposed_name}");
                let signature = slice_trimmed(text, node.span.start, node.span.end);
                let item = DocItem {
                    kind: "eff",
                    name: exposed_name.to_owned(),
                    qualified: qualified.clone(),
                    visibility: "pub",
                    signature,
                    doc,
                    gc_class: None,
                    effects: Vec::new(),
                };
                if matches_query(&item, query) && seen_qualified.insert(qualified) {
                    out.push(item);
                }
                return;
            }
            StmtKind::Sub { name, items, .. } if name.value == target_name => {
                let sub_prefix = format!("{prefix}::{exposed_name}");
                if allowed_by_no.is_none() {
                    let item = DocItem {
                        kind: "sub",
                        name: exposed_name.to_owned(),
                        qualified: sub_prefix.clone(),
                        visibility: "pub",
                        signature: format!("pub sub {}", name.value),
                        doc,
                        gc_class: None,
                        effects: Vec::new(),
                    };
                    if matches_query(&item, query) && seen_qualified.insert(sub_prefix.clone()) {
                        out.push(item);
                    }
                }
                collect_stmt_docs(
                    &ast,
                    text,
                    items,
                    &sub_prefix,
                    false,
                    query,
                    allowed_by_no,
                    ast_cache,
                    seen_qualified,
                    out,
                );
                return;
            }
            StmtKind::Binding(binding) => {
                if let Pattern::Binding(_, name) = &ast.pattern(binding.pattern).value
                    && name.value == target_name
                {
                    if allowed_by_no.is_some() {
                        return;
                    }
                    let qualified = format!("{prefix}::{exposed_name}");
                    let signature = slice_trimmed(text, node.span.start, node.span.end);
                    let item = DocItem {
                        kind: "const",
                        name: exposed_name.to_owned(),
                        qualified: qualified.clone(),
                        visibility: "pub",
                        signature,
                        doc,
                        gc_class: None,
                        effects: Vec::new(),
                    };
                    if matches_query(&item, query) && seen_qualified.insert(qualified) {
                        out.push(item);
                    }
                    return;
                }
            }
            StmtKind::Import(inner_imp) => {
                if let Some(next_stem) = stdlib_import_stem(inner_imp)
                    && let ImportTarget::Items(entries) = &inner_imp.target
                {
                    for (orig, alias) in entries {
                        let inner_exposed = alias
                            .as_ref()
                            .map_or(orig.value.as_str(), |a| a.value.as_str());
                        if inner_exposed == target_name {
                            expand_stdlib_symbol(
                                next_stem,
                                &orig.value,
                                exposed_name,
                                prefix,
                                query,
                                allowed_by_no,
                                ast_cache,
                                visited,
                                depth + 1,
                                seen_qualified,
                                out,
                            );
                            return;
                        }
                    }
                }
            }
            _ => {}
        }
    }
    // Pass 2: sum variant constructors (e.g. `Some`, `None`, `Ok`, `Err`) when no top-level declaration matched.
    for &stmt_id in &ast.items {
        let node = ast.stmt(stmt_id);
        let stmt = &node.value;
        if stmt.visibility != Visibility::Public {
            continue;
        }
        if let StmtKind::Type(decl) = &stmt.kind
            && let TypeDefinition::Sum(variants) = &decl.definition
        {
            for variant in variants {
                if let Variant::Constructor {
                    name,
                    payload,
                    result,
                    ..
                } = variant
                    && name.value == target_name
                {
                    if allowed_by_no.is_some() {
                        return;
                    }
                    let payload_str = payload.as_ref().map_or_else(String::new, |ps| {
                        let parts: Vec<String> = ps
                            .iter()
                            .map(|(_, tid)| {
                                let sp = ast.ty(*tid).span;
                                slice_trimmed(text, sp.start, sp.end)
                            })
                            .collect();
                        format!("({})", parts.join(", "))
                    });
                    let res_str = result.map_or_else(String::new, |rt| {
                        let sp = ast.ty(rt).span;
                        format!(" -> {}", slice_trimmed(text, sp.start, sp.end))
                    });
                    let signature = format!(
                        "{}::{}{}{}",
                        decl.name.value, name.value, payload_str, res_str
                    );
                    let qualified = format!("{prefix}::{exposed_name}");
                    let item = DocItem {
                        kind: "variant",
                        name: exposed_name.to_owned(),
                        qualified: qualified.clone(),
                        visibility: "pub",
                        signature,
                        doc: extract_doc_comment(text, name.span.start, false),
                        gc_class: None,
                        effects: Vec::new(),
                    };
                    if matches_query(&item, query) && seen_qualified.insert(qualified) {
                        out.push(item);
                    }
                    return;
                }
            }
        }
    }
}

fn slice_trimmed(text: &str, start: usize, end: usize) -> String {
    let clamped_start = start.min(text.len());
    let clamped_end = end.min(text.len()).max(clamped_start);
    text.get(clamped_start..clamped_end)
        .unwrap_or("")
        .trim()
        .to_owned()
}

fn matches_query(item: &DocItem, query: &DocQuery) -> bool {
    if !query.symbols.is_empty() {
        let sym_ok = query.symbols.iter().any(|wanted| {
            item.qualified == *wanted
                || item.name == *wanted
                || item.qualified.ends_with(&format!("::{wanted}"))
        });
        if !sym_ok {
            return false;
        }
    }
    if let Some(needle) = &query.search {
        let q = needle.to_ascii_lowercase();
        let in_name = item.qualified.to_ascii_lowercase().contains(&q);
        let in_sig = item.signature.to_ascii_lowercase().contains(&q);
        let in_doc = item
            .doc
            .as_deref()
            .is_some_and(|d| d.to_ascii_lowercase().contains(&q));
        if !in_name && !in_sig && !in_doc {
            return false;
        }
    }
    true
}

fn to_pascal(stem: &str) -> String {
    stem.split('_')
        .filter(|s| !s.is_empty())
        .map(|part| {
            let mut chars = part.chars();
            match chars.next() {
                Some(first) => {
                    let mut s = first.to_uppercase().to_string();
                    s.push_str(chars.as_str());
                    s
                }
                None => String::new(),
            }
        })
        .collect()
}
