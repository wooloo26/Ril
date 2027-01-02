//! Fast AST-based API documentation generator (`ril doc`).
//!
//! Ordinary API queries need only parsed ASTs and leading comments. Modules
//! that generate declarations use the expansion tree. Filtered queries use
//! the compiler's behavior analysis on the same declaration identities.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    rc::Rc,
};

use lang_source::{
    span::{FileId, SourceFile, Span},
    target::NoProfile,
};
use lang_syntax::{
    doc::{extract_doc_comment, extract_module_doc},
    lexer,
    macro_syntax::MacroDefinition,
    parser::{self, FileKind},
    syntax::{
        Ast, Import, ImportTarget, Pattern, StmtId, StmtKind, TypeDefinition, TypeKind, Variant,
        Visibility,
    },
};
use serde::Serialize;

use crate::{Compiler, collect_ril_files_checked};

#[cfg(test)]
mod tests;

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
    pub inherited_no: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub effects: Vec<String>,
}

#[derive(Clone, Debug)]
struct FunctionMeta {
    gc_class: &'static str,
    effects: Vec<String>,
}

type AllowedFunctions = BTreeMap<Span, FunctionMeta>;

fn classify_stdlib(
    compiler: &Compiler,
    module: Option<&str>,
    profile: NoProfile,
) -> Result<AllowedFunctions, String> {
    let inspected = compiler.inspect_stdlib(module, profile, &[])?;
    Ok(inspected
        .functions
        .into_iter()
        .map(|f| {
            // Documentation parses each file under its canonical import path.
            let file = FileId::from_path(Path::new(&f.module));
            (
                Span {
                    file,
                    ..f.name_span
                },
                FunctionMeta {
                    gc_class: f.gc_class,
                    effects: f.effects,
                },
            )
        })
        .collect())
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
                        "fn" | "meta fn" | "quote fn" | "with fn" | "op" => fns += 1,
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
                if !item.inherited_no.is_empty() {
                    meta_tags.push(format!("@no({})", item.inherited_no.join(", ")));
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

    let allowed_by_no = if query.no_filter.is_empty() {
        None
    } else {
        let filter_module = if query.expand { None } else { module };
        Some(classify_stdlib(compiler, filter_module, query.no_filter)?)
    };

    let mut ast_cache = DocAstCache::default();
    let parent_reexported_children: BTreeSet<String> = if module.is_none() {
        let mut hidden = BTreeSet::new();
        for &(stem, _) in &selected {
            let mod_name = format!("std/{stem}");
            let child_prefix = format!("{stem}/");
            if let Ok(parsed) = ast_cache.load(&mod_name) {
                let (_, ast) = parsed.as_ref();
                for &stmt_id in &ast.items {
                    let node = ast.stmt(stmt_id);
                    if node.value.visibility == Visibility::Public
                        && let StmtKind::Import(imp) = &node.value.kind
                        && let Some(child_stem) = stdlib_import_stem(imp)
                        && child_stem.starts_with(&child_prefix)
                    {
                        hidden.insert(child_stem);
                    }
                }
            }
        }
        hidden
    } else {
        BTreeSet::new()
    };

    let mut modules = Vec::new();
    for &(stem, pascal) in &selected {
        if parent_reexported_children.contains(stem) {
            continue;
        }
        let mod_name = format!("std/{stem}");
        let parsed = ast_cache.load(&mod_name)?;
        let mut doc_mod = extract_file_doc(
            &mod_name,
            pascal,
            &parsed,
            query,
            allowed_by_no.as_ref(),
            &mut ast_cache,
        );
        let has_filters =
            query.search.is_some() || !query.symbols.is_empty() || allowed_by_no.is_some();
        if (has_filters || (module.is_none() && !query.include_private)) && doc_mod.items.is_empty()
        {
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

pub fn build_path_doc(
    compiler: &Compiler,
    path: &Path,
    query: &DocQuery,
) -> Result<DocReport, String> {
    // The file collector returns canonical paths. Match against the same form even
    // for relative CLI arguments and packages reached through a symlink.
    let target = path
        .canonicalize()
        .map_err(|e| format!("{}: {e}", path.display()))?;
    let single_file = target.is_file();
    let root = if single_file {
        target.parent().unwrap_or(&target).to_path_buf()
    } else if target.join("src").is_dir() {
        target
            .join("src")
            .canonicalize()
            .map_err(|e| e.to_string())?
    } else {
        target.clone()
    };
    let package = crate::package::find_manifest_for(&target).and_then(|(dir, manifest)| {
        let name = manifest.name.filter(|_| !manifest.is_stdlib)?;
        let src = dir.join("src").canonicalize().ok()?;
        root.starts_with(&src).then_some((name, src))
    });
    let mut cache = DocAstCache {
        expander: query.no_filter.is_empty().then(|| compiler.clone()),
        ..DocAstCache::default()
    };
    let mut names = BTreeMap::new();
    if let Some((name, _)) = &package {
        names.insert("pkg".to_owned(), name.clone());
    }

    // Index sibling modules for re-exports even when only a single file was requested.
    let expanded_src = package
        .as_ref()
        .filter(|_| query.expand || !query.no_filter.is_empty())
        .map(|(_, src)| src);
    let scan_root = expanded_src.unwrap_or(&root);
    let files = if single_file && expanded_src.is_none() {
        vec![target.clone()]
    } else {
        collect_ril_files_checked(std::slice::from_ref(scan_root), &[])?
    };
    let mut selected = Vec::new();
    for file in files {
        let Ok(relative) = file.strip_prefix(scan_root) else {
            continue;
        };
        if file != target && lang_hir::is_test_module_path(relative) {
            continue;
        }
        let (key, module) = if let Some((name, src)) = &package {
            let rel = file.strip_prefix(src).map_err(|e| e.to_string())?;
            let key = lang_hir::module_key_with_packages(&Path::new("pkg").join(rel), &names);
            let key = key.to_string_lossy().replace('\\', "/");
            let module = key.replacen("pkg", name, 1);
            (key, module)
        } else {
            let module = relative.to_string_lossy().replace('\\', "/");
            (module.clone(), module)
        };
        if file == target || (!single_file && file.starts_with(&root)) {
            let stem = file
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("module");
            selected.push((module, to_pascal(stem), key.clone()));
        }
        if let Some(other) = cache.files.insert(key.clone(), file.clone()) {
            return Err(format!(
                "duplicate module {key} in {} and {}",
                other.display(),
                file.display()
            ));
        }
    }

    selected.sort();
    let allowed = if query.no_filter.is_empty() {
        None
    } else {
        Some(cache.classify_local(compiler, &selected, query.no_filter)?)
    };
    let mut modules = Vec::new();
    for (module, namespace, key) in selected {
        let parsed = cache.load(&key)?;
        let doc_mod = extract_file_doc(
            &module,
            &namespace,
            &parsed,
            query,
            allowed.as_ref(),
            &mut cache,
        );
        if (query.search.is_some() || !query.symbols.is_empty() || allowed.is_some())
            && doc_mod.items.is_empty()
        {
            continue;
        }
        modules.push(doc_mod);
    }
    Ok(DocReport {
        target: package.map_or_else(|| path.display().to_string(), |(name, _)| name),
        no_filter: query.no_filter.names(),
        modules,
    })
}

type ParsedModule = Rc<(SourceFile, Ast)>;

#[derive(Default)]
struct DocAstCache {
    expander: Option<Compiler>,
    files: BTreeMap<String, PathBuf>,
    parsed: BTreeMap<String, ParsedModule>,
    expanding: BTreeSet<String>,
}

// A macro in an ordinary expression does not require analysis for docs.
// Keep the fast parser-only path for unrelated declarations.
fn has_generated_api(ast: &Ast) -> bool {
    use lang_syntax::{
        macro_syntax::MacroPosition,
        syntax::{Expr, Type},
    };
    let declarations = |items: &[StmtId]| {
        items.iter().any(|&id| {
            matches!(ast.stmt(id).value.kind, StmtKind::Expr(expr) if matches!(ast.expr(expr).value, Expr::Macro(_)))
        })
    };
    declarations(&ast.items)
        || ast.statements().any(
            |stmt| matches!(&stmt.value.kind, StmtKind::Sub { items, .. } if declarations(items)),
        )
        || ast
            .types_iter()
            .any(|ty| matches!(ty.value, Type::Macro(_)))
        || ast.macro_insertions().iter().any(|entry| {
            matches!(
                entry.position,
                MacroPosition::Variants
                    | MacroPosition::RecordFields
                    | MacroPosition::ForeignFunctions
            )
        })
}

impl DocAstCache {
    /// Keep the package key for re-export lookup and the compiler's file
    /// identity for matching behavior summaries to generated signatures.
    fn install_expanded(
        &mut self,
        key: &str,
        file: &lang_hir::File,
    ) -> Result<ParsedModule, String> {
        let source =
            SourceFile::from_bytes(file.id, PathBuf::from(key), file.source_text().as_bytes())
                .map_err(|error| format!("read {key}: {error:?}"))?;
        let module = Rc::new((source, (*file.ast).clone()));
        self.parsed.insert(key.to_owned(), module.clone());
        Ok(module)
    }

    fn classify_local(
        &mut self,
        compiler: &Compiler,
        selected: &[(String, String, String)],
        profile: NoProfile,
    ) -> Result<AllowedFunctions, String> {
        // A thin root need not import any of the optional modules. Analyze
        // each unvisited entry and index the declarations by their source spans
        // so aliases and identically named functions in other files stay distinct.
        let ids: BTreeMap<_, _> = self
            .files
            .iter()
            .map(|(key, file)| (file.clone(), key.clone()))
            .collect();
        let mut visited = BTreeSet::new();
        let mut needs_stdlib = false;
        let mut allowed = BTreeMap::new();
        for (_, _, key) in selected {
            let file = self
                .files
                .get(key)
                .ok_or_else(|| format!("unknown module {key}"))?;
            if visited.contains(file) {
                continue;
            }
            let (pkg, paths) = crate::load_package_with_paths(file, crate::infer_unit(file))?;
            let (typed, analysis) = compiler.analyze_cached(&pkg).map_err(|diags| {
                let errors = diags
                    .iter()
                    .map(|d| d.message.as_str())
                    .collect::<Vec<_>>()
                    .join("\n");
                format!("{}: {errors}", file.display())
            })?;
            let mut file_ids = BTreeMap::new();
            for source in typed.hir.files() {
                if let Some(path) = paths.get(&source.path)
                    && let Some(key) = ids.get(path)
                    && visited.insert(path.clone())
                {
                    // A behavior filter must use the same coordinates as the
                    // AST consumed by collect_stmt_docs. Body-only expansion
                    // can shift every later signature in an otherwise plain file.
                    let expanded = !source.macro_expansions().is_empty()
                        && has_generated_api(&source.original().ast);
                    if expanded {
                        self.install_expanded(key, source)?;
                    }
                    file_ids.insert(source.id, (expanded, FileId::from_path(Path::new(key))));
                    needs_stdlib |= reexports_stdlib(&source.ast, &source.ast.items);
                }
            }
            for (def_id, def) in typed.hir.definitions() {
                let Some(&(expanded, file)) = file_ids.get(&def.name.span.file) else {
                    continue;
                };
                if !matches!(
                    def.kind,
                    lang_hir::DefinitionKind::Function | lang_hir::DefinitionKind::Primitive(_)
                ) || def.stmt.is_some_and(|id| {
                    matches!(
                        &typed.hir.file(def.name.span.file).ast.stmt(id).value.kind,
                        StmtKind::Function(fun) if fun.is_meta
                    )
                }) {
                    continue;
                }
                if let Some(fact) =
                    crate::inspect::classify_function(&typed, &analysis, def_id, profile)
                {
                    let name = if expanded {
                        def.name.span
                    } else {
                        Span {
                            file,
                            ..typed
                                .hir
                                .file(def.name.span.file)
                                .authored_span(def.name.span)
                        }
                    };
                    allowed.insert(
                        name,
                        FunctionMeta {
                            gc_class: fact.gc_class,
                            effects: fact.effects,
                        },
                    );
                }
            }
        }
        // An importing package only checks the portions of std needed by its
        // bodies. Re-exports need the full summaries, even when never called.
        if needs_stdlib {
            allowed.extend(classify_stdlib(compiler, None, profile)?);
        }
        Ok(allowed)
    }

    fn parse(&mut self, key: &str, bytes: &[u8]) -> Result<ParsedModule, String> {
        let source =
            SourceFile::from_bytes(FileId::from_path(Path::new(key)), PathBuf::from(key), bytes)
                .map_err(|e| format!("read {key}: {e:?}"))?;
        let lexed = lexer::lex_with_recovery(&source);
        let parsed = parser::parse_with_recovery(&source, &lexed.tokens, FileKind::Module);
        // Re-export lookup loads modules on demand. Only analyze a requested
        // source module whose signatures depend on generated syntax.
        if let Some(compiler) = &self.expander
            && let Some(path) = self.files.get(key)
            && has_generated_api(&parsed.ast)
        {
            let (package, paths) = crate::load_package_with_paths(path, crate::infer_unit(path))?;
            let partial = compiler.analyze_partial_ephemeral(&package);
            if let Some(typed) = partial.typed
                && let Some(file) = typed
                    .hir
                    .files()
                    .find(|source| paths.get(&source.path) == Some(path))
                && !file.macro_expansions().is_empty()
            {
                return self.install_expanded(key, file);
            }
        }
        let module = Rc::new((source, parsed.ast));
        self.parsed.insert(key.to_owned(), module.clone());
        Ok(module)
    }

    fn load(&mut self, key: &str) -> Result<ParsedModule, String> {
        let key = key.split_once("::").map_or(key, |(file, _)| file);
        if let Some(module) = self.parsed.get(key) {
            return Ok(module.clone());
        }
        if let Some(stem) = key.strip_prefix("std/")
            && let Some(source) = lang_hir::stdlib_source(stem)
        {
            return self.parse(key, source.as_bytes());
        }
        let path = self
            .files
            .get(key)
            .ok_or_else(|| format!("unknown module {key}"))?;
        let bytes = fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?;
        self.parse(key, &bytes)
    }

    fn import_key(&self, current: &str, imp: &Import) -> Option<String> {
        let mut key = if let Some(stem) = stdlib_import_stem(imp) {
            format!("std/{stem}")
        } else if let Some(file) = &imp.file {
            if file.first()?.value != "pkg" {
                return None;
            }
            let path = file
                .iter()
                .map(|p| p.value.as_str())
                .collect::<Vec<_>>()
                .join("/");
            self.files.contains_key(&path).then_some(path)?
        } else {
            current.to_owned()
        };
        for part in &imp.modules {
            if part.value == "Super" {
                key.truncate(key.rfind("::")?);
            } else {
                key.push_str("::");
                key.push_str(&part.value);
            }
        }
        // Leave unrelated imports (e.g. constructors of a local sum) intact.
        if imp.file.is_none() {
            let file = key.split_once("::").map_or(key.as_str(), |(file, _)| file);
            let (src, ast) = self.parsed.get(file)?.as_ref();
            doc_scope(ast, src.text(), &key)?;
        }
        Some(key)
    }
}

/// Resolve a file or nested sub without walking into its unexported siblings.
fn doc_scope<'a>(ast: &'a Ast, text: &str, key: &str) -> Option<(&'a [StmtId], Vec<String>)> {
    let mut items = ast.items.as_slice();
    let mut inherited = Vec::new();
    for (depth, part) in key.split("::").enumerate() {
        if depth != 0 {
            items = items
                .iter()
                .find_map(|&id| match &ast.stmt(id).value.kind {
                    StmtKind::Sub { name, items } if name.value == part => Some(items.as_slice()),
                    _ => None,
                })?;
        }
        for &id in items {
            if let StmtKind::ModuleForbids(paths) = &ast.stmt(id).value.kind {
                for path in paths {
                    let name = slice_trimmed(text, path.span.start, path.span.end);
                    if !inherited.contains(&name) {
                        inherited.push(name);
                    }
                }
            }
        }
    }
    Some((items, inherited))
}

fn compact_signature(sig: &str) -> String {
    sig.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect::<Vec<_>>()
        .join(" ")
}

fn render_prelude_overview_block() -> Option<String> {
    let mut cache = DocAstCache::default();
    let prelude = cache.load("std/prelude").ok()?;
    let (_, ast) = prelude.as_ref();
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
                        let label = alias.as_ref().map_or_else(
                            || to_pascal(stem.rsplit('/').next().unwrap_or(&stem)),
                            |a| a.value.clone(),
                        );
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
            StmtKind::Macro(definition) => direct_items.push(definition.name.value.clone()),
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

fn reexports_stdlib(ast: &Ast, items: &[StmtId]) -> bool {
    items.iter().any(|&id| {
        let stmt = &ast.stmt(id).value;
        match &stmt.kind {
            StmtKind::Import(imp) => {
                stmt.visibility == Visibility::Public && stdlib_import_stem(imp).is_some()
            }
            StmtKind::Sub { items, .. } => reexports_stdlib(ast, items),
            _ => false,
        }
    })
}

fn stdlib_import_stem(imp: &Import) -> Option<String> {
    let file = imp.file.as_ref()?;
    if file.len() >= 2 && file.first()?.value == "std" {
        Some(
            file.iter()
                .skip(1)
                .map(|seg| seg.value.as_str())
                .collect::<Vec<_>>()
                .join("/"),
        )
    } else {
        None
    }
}

fn extract_file_doc(
    module: &str,
    namespace: &str,
    parsed: &(SourceFile, Ast),
    query: &DocQuery,
    allowed_by_no: Option<&AllowedFunctions>,
    ast_cache: &mut DocAstCache,
) -> DocModule {
    let (source, ast) = parsed;
    let text = source.text();
    let module_doc = extract_module_doc(text);
    let mut items = Vec::new();
    let mut seen_qualified = BTreeSet::new();
    collect_stmt_docs(
        ast,
        text,
        &ast.items,
        &source.path().to_string_lossy(),
        namespace,
        false,
        query,
        allowed_by_no,
        ast_cache,
        &mut seen_qualified,
        &mut items,
    );
    if module == "std/macro" && allowed_by_no.is_none() {
        collect_macro_builtin_docs(query, &mut seen_qualified, &mut items);
    }
    DocModule {
        module: module.to_owned(),
        namespace: namespace.to_owned(),
        doc: module_doc,
        items,
    }
}

fn collect_macro_builtin_docs(
    query: &DocQuery,
    seen_qualified: &mut BTreeSet<String>,
    out: &mut Vec<DocItem>,
) {
    for builtin in crate::help_text::macro_builtin_docs() {
        let qualified = format!("Macro::{}", builtin.name);
        let item = DocItem {
            kind: builtin.kind,
            name: builtin.name.to_owned(),
            qualified: qualified.clone(),
            visibility: "pub",
            signature: builtin.signature.to_owned(),
            doc: Some(builtin.doc.to_owned()),
            gc_class: None,
            inherited_no: Vec::new(),
            effects: Vec::new(),
        };
        if matches_query(&item, query) && seen_qualified.insert(qualified) {
            out.push(item);
        }
    }
}

/// Preserve input modes and higher-order parameters without including the template.
pub fn macro_signature(text: &str, declaration: Span, definition: &MacroDefinition) -> String {
    slice_trimmed(text, declaration.start, definition.body.open.span.start)
}

fn macro_item(
    text: &str,
    declaration: Span,
    definition: &MacroDefinition,
    prefix: &str,
    exposed_name: &str,
    visibility: &'static str,
) -> DocItem {
    DocItem {
        kind: if definition.is_template {
            "quote fn"
        } else {
            "meta fn"
        },
        name: exposed_name.to_owned(),
        qualified: format!("{prefix}::{exposed_name}"),
        visibility,
        signature: macro_signature(text, declaration, definition),
        doc: extract_doc_comment(text, declaration.start, false),
        gc_class: None,
        inherited_no: Vec::new(),
        effects: Vec::new(),
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_stmt_docs(
    ast: &Ast,
    text: &str,
    stmts: &[StmtId],
    key: &str,
    prefix: &str,
    in_effect: bool,
    query: &DocQuery,
    allowed_by_no: Option<&AllowedFunctions>,
    ast_cache: &mut DocAstCache,
    seen_qualified: &mut BTreeSet<String>,
    out: &mut Vec<DocItem>,
) {
    let inherited_no = doc_scope(ast, text, key).map_or_else(Vec::new, |(_, no)| no);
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
            StmtKind::Macro(definition) if allowed_by_no.is_none() => {
                let item = macro_item(
                    text,
                    node.span,
                    definition,
                    prefix,
                    &definition.name.value,
                    vis_str,
                );
                // A macro and an ordinary function can share a spelling.
                if matches_query(&item, query)
                    && seen_qualified.insert(format!("macro {}", item.qualified))
                {
                    out.push(item);
                }
            }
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
                let (signature, implicit_gc) =
                    render_function_signature(text, node.span.start, sig_end, fun);
                let fn_meta = allowed_by_no.and_then(|map| map.get(&fun.name.span));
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
                    gc_class: fn_meta.map(|m| m.gc_class).or(implicit_gc),
                    inherited_no: inherited_no.clone(),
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
                    inherited_no: Vec::new(),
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
                        inherited_no: Vec::new(),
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
                    key,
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
                    inherited_no: Vec::new(),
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
                    &format!("{key}::{}", name.value),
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
                    key,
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
                        inherited_no: Vec::new(),
                        effects: Vec::new(),
                    };
                    if matches_query(&item, query) && seen_qualified.insert(qualified) {
                        out.push(item);
                    }
                }
            }
            StmtKind::Import(imp) if stmt.visibility == Visibility::Public => {
                // A private sub has no public path of its own. Show the selected
                // members under their exported names even in the default view.
                let local_export = imp.file.is_none()
                    && matches!(imp.target, ImportTarget::Items(_))
                    && imp.modules.first().is_some_and(|root| {
                        stmts.iter().any(|&id| {
                            let stmt = &ast.stmt(id).value;
                            stmt.visibility != Visibility::Public
                                && matches!(&stmt.kind, StmtKind::Sub { name, .. } if name.value == root.value)
                        })
                    });
                let file_key = key.split_once("::").map_or(key, |(f, _)| f);
                let resolved_key = ast_cache.import_key(key, imp);
                let child_export = file_key.starts_with("std/")
                    && resolved_key.as_deref().is_some_and(|imp_key| {
                        let prefix_dir = format!("{file_key}/");
                        imp_key.starts_with(&prefix_dir)
                    });
                if (local_export || child_export || query.expand || allowed_by_no.is_some())
                    && let Some(target_key) = resolved_key
                {
                    let mut visited = BTreeSet::new();
                    expand_import(
                        &target_key,
                        imp,
                        prefix,
                        child_export,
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
                    inherited_no: Vec::new(),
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
fn expand_import(
    key: &str,
    imp: &Import,
    prefix: &str,
    inline_module: bool,
    query: &DocQuery,
    allowed_by_no: Option<&AllowedFunctions>,
    ast_cache: &mut DocAstCache,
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
            if inline_module {
                let Ok(parsed) = ast_cache.load(key) else {
                    return;
                };
                let (src, ast) = parsed.as_ref();
                let Some((items, _)) = doc_scope(ast, src.text(), key) else {
                    return;
                };
                if !ast_cache.expanding.insert(key.to_owned()) {
                    return;
                }
                let alias_name = alias.as_ref().map_or_else(
                    || to_pascal(key.rsplit('/').next().unwrap_or(key)),
                    |a| a.value.clone(),
                );
                let child_prefix = format!("{prefix}::{alias_name}");
                collect_stmt_docs(
                    ast,
                    src.text(),
                    items,
                    key,
                    &child_prefix,
                    false,
                    query,
                    allowed_by_no,
                    ast_cache,
                    seen_qualified,
                    out,
                );
                ast_cache.expanding.remove(key);
                return;
            }
            if allowed_by_no.is_some() {
                return;
            }
            let alias_name = alias.as_ref().map_or_else(
                || to_pascal(key.rsplit('/').next().unwrap_or(key)),
                |a| a.value.clone(),
            );
            let (summary, fn_count, type_count) = ast_cache
                .load(key)
                .map(|parsed| {
                    let (src, ast) = parsed.as_ref();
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
                            StmtKind::Function(_) | StmtKind::Macro(_) => fns += 1,
                            StmtKind::Type(_) => types += 1,
                            _ => {}
                        }
                    }
                    (doc_line, fns, types)
                })
                .unwrap_or_default();
            let mut detail = format!("{fn_count} fn, {type_count} type");
            if key.starts_with("std/") {
                detail.push_str(&format!("; `ril doc {key}`"));
            }
            if !summary.is_empty() {
                detail = format!("{summary} ({detail})");
            }
            let signature = if let Some(a) = alias {
                format!("pub use {key} as {}", a.value)
            } else {
                format!("pub use {key}")
            };
            let qualified = format!("{prefix}::{alias_name}");
            let dedup_key = format!("{prefix}::use:{alias_name}");
            let item = DocItem {
                kind: "reexport",
                name: alias_name,
                qualified,
                visibility: "pub",
                signature,
                doc: Some(detail),
                gc_class: None,
                inherited_no: Vec::new(),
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
                expand_symbol(
                    key,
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
            let Ok(parsed) = ast_cache.load(key) else {
                return;
            };
            let (src, ast) = parsed.as_ref();
            let Some((items, _)) = doc_scope(ast, src.text(), key) else {
                return;
            };
            if !ast_cache.expanding.insert(key.to_owned()) {
                return;
            }
            collect_stmt_docs(
                ast,
                src.text(),
                items,
                key,
                prefix,
                false,
                query,
                allowed_by_no,
                ast_cache,
                seen_qualified,
                out,
            );
            ast_cache.expanding.remove(key);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn expand_symbol(
    key: &str,
    target_name: &str,
    exposed_name: &str,
    prefix: &str,
    query: &DocQuery,
    allowed_by_no: Option<&AllowedFunctions>,
    ast_cache: &mut DocAstCache,
    visited: &mut BTreeSet<(String, String)>,
    depth: usize,
    seen_qualified: &mut BTreeSet<String>,
    out: &mut Vec<DocItem>,
) {
    if depth >= 4 || !visited.insert((key.to_owned(), target_name.to_owned())) {
        return;
    }
    let Ok(parsed) = ast_cache.load(key) else {
        return;
    };
    let (src, ast) = parsed.as_ref();
    let text = src.text();
    let Some((items, inherited_no)) = doc_scope(ast, text, key) else {
        return;
    };
    if allowed_by_no.is_none() {
        for &statement in items {
            let node = ast.stmt(statement);
            if node.value.visibility == Visibility::Public
                && let StmtKind::Macro(definition) = &node.value.kind
                && definition.name.value == target_name
            {
                let item = macro_item(text, node.span, definition, prefix, exposed_name, "pub");
                if matches_query(&item, query)
                    && seen_qualified.insert(format!("macro {}", item.qualified))
                {
                    out.push(item);
                }
            }
        }
    }
    for &stmt_id in items {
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
                let qualified = format!("{prefix}::{exposed_name}");
                let fn_meta = allowed_by_no.and_then(|map| map.get(&fun.name.span));
                if allowed_by_no.is_some() && fn_meta.is_none() {
                    return;
                }
                let sig_end = fun
                    .body
                    .map_or(node.span.end, |body| ast.expr(body).span.start);
                let (signature, implicit_gc) =
                    render_function_signature(text, node.span.start, sig_end, fun);
                let item = DocItem {
                    kind,
                    name: exposed_name.to_owned(),
                    qualified: qualified.clone(),
                    visibility: "pub",
                    signature,
                    doc,
                    gc_class: fn_meta.map(|m| m.gc_class).or(implicit_gc),
                    inherited_no: inherited_no.clone(),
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
                    inherited_no: Vec::new(),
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
                        inherited_no: Vec::new(),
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
                    key,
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
                    inherited_no: Vec::new(),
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
                        inherited_no: Vec::new(),
                        effects: Vec::new(),
                    };
                    if matches_query(&item, query) && seen_qualified.insert(sub_prefix.clone()) {
                        out.push(item);
                    }
                }
                collect_stmt_docs(
                    ast,
                    text,
                    items,
                    &format!("{key}::{}", name.value),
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
                        inherited_no: Vec::new(),
                        effects: Vec::new(),
                    };
                    if matches_query(&item, query) && seen_qualified.insert(qualified) {
                        out.push(item);
                    }
                    return;
                }
            }
            StmtKind::Import(inner_imp) => {
                if let Some(next_key) = ast_cache.import_key(key, inner_imp)
                    && let ImportTarget::Items(entries) = &inner_imp.target
                {
                    for (orig, alias) in entries {
                        let inner_exposed = alias
                            .as_ref()
                            .map_or(orig.value.as_str(), |a| a.value.as_str());
                        if inner_exposed == target_name {
                            expand_symbol(
                                &next_key,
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
    for &stmt_id in items {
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
                        inherited_no: Vec::new(),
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
    let signature = text.get(clamped_start..clamped_end).unwrap_or("").trim();
    dedent_signature(text, clamped_start, signature)
}

fn dedent_signature(text: &str, clamped_start: usize, signature: &str) -> String {
    // Render nested and re-exported declarations at column zero, preserving
    // relative indentation. Keep literal contents intact in raw strings.
    let indent = text
        .get(..clamped_start)
        .and_then(|head| head.rsplit('\n').next())
        .unwrap_or("");
    if indent.is_empty()
        || !indent.trim().is_empty()
        || !signature.contains('\n')
        || signature.contains("#\"")
    {
        return signature.to_owned();
    }
    signature.replace(&format!("\n{indent}"), "\n")
}

/// Extracts explicit `@gc` / `@alloc` annotations from a function's obligations clause
/// (`params_close_span.end .. arrow_span.start`) so displayed signatures omit implicit behaviors
/// while surfacing allocation behavior in trailing `-- [gc]` / `-- [alloc]` tags.
fn render_function_signature(
    text: &str,
    stmt_start: usize,
    sig_end: usize,
    fun: &lang_syntax::syntax::Function,
) -> (String, Option<&'static str>) {
    let raw = slice_trimmed(text, stmt_start, sig_end);
    let obl_start = fun.signature.params_close_span.end;
    let obl_end = fun.signature.arrow_span.start;
    if obl_start < stmt_start || obl_end > sig_end || obl_start >= obl_end {
        return (raw, None);
    }
    let (Some(before), Some(obl), Some(after)) = (
        text.get(stmt_start..obl_start),
        text.get(obl_start..obl_end),
        text.get(obl_end..sig_end),
    ) else {
        return (raw, None);
    };
    let (cleaned_obl, Some(tag)) = strip_implicit_alloc_effects(obl) else {
        return (raw, None);
    };
    let mut combined = String::with_capacity(before.len() + cleaned_obl.len() + after.len());
    combined.push_str(before);
    combined.push_str(&cleaned_obl);
    combined.push_str(after);
    (
        dedent_signature(text, stmt_start.min(text.len()), combined.trim()),
        Some(tag),
    )
}

const fn is_effect_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'_' | b':')
}

fn strip_implicit_alloc_effects(obl: &str) -> (String, Option<&'static str>) {
    let bytes = obl.as_bytes();
    let mut out = String::with_capacity(obl.len());
    let mut i = 0usize;
    let mut has_gc = false;
    let mut has_alloc = false;

    while i < bytes.len() {
        let matched = if obl.get(i..).is_some_and(|rest| rest.starts_with("@gc")) {
            Some(("@gc", true))
        } else if obl.get(i..).is_some_and(|rest| rest.starts_with("@alloc")) {
            Some(("@alloc", false))
        } else {
            None
        };
        if let Some((tok, is_gc)) = matched {
            let prev_ok = i == 0 || !bytes.get(i - 1).copied().is_some_and(is_effect_ident_byte);
            let next_idx = i + tok.len();
            let next_ok = !bytes
                .get(next_idx)
                .copied()
                .is_some_and(is_effect_ident_byte);
            if prev_ok && next_ok {
                if is_gc {
                    has_gc = true;
                } else {
                    has_alloc = true;
                }
                i = next_idx;
                if bytes.get(i) == Some(&b' ') {
                    i += 1;
                } else if bytes.get(i).is_none_or(|&b| b == b'\n') {
                    if let Some(last_nl) = out.rfind('\n') {
                        let tail_ws = out
                            .get(last_nl + 1..)
                            .is_some_and(|tail| tail.chars().all(|c| c == ' ' || c == '\t'));
                        if tail_ws {
                            if bytes.get(i) == Some(&b'\n') {
                                out.truncate(last_nl);
                            } else {
                                out.truncate(last_nl + 1);
                            }
                        } else if out.ends_with(' ') {
                            out.pop();
                        }
                    } else if out.ends_with(' ') {
                        out.pop();
                    }
                }
                continue;
            }
        }
        let Some(ch) = obl.get(i..).and_then(|rest| rest.chars().next()) else {
            break;
        };
        out.push(ch);
        i += ch.len_utf8();
    }

    let tag = if has_gc {
        Some("gc")
    } else if has_alloc {
        Some("alloc")
    } else {
        None
    };
    (out, tag)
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
        let in_header = !item.inherited_no.is_empty()
            && format!("@no({})", item.inherited_no.join(", "))
                .to_ascii_lowercase()
                .contains(&q);
        if !in_name && !in_sig && !in_doc && !in_header {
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
