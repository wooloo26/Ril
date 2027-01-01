//! Expansion provenance. Source and generated text never appear by default.
use super::{
    FileIndex, InspectQuery, display_symbol_name, find_enclosing_fn, symbol_matches_filter,
};
use lang_hir::{DefinitionId, MacroExpansion, MacroInputMode};
use lang_ty::TypedProgram;
use serde::Serialize;

#[derive(Clone, Debug, Serialize)]
pub struct MacroInputFact {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    pub mode: &'static str,
    pub loc: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub evaluation_order: Option<usize>,
}

#[derive(Clone, Debug, Serialize)]
pub struct MacroFrame {
    pub name: String,
    pub loc: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub definition: Option<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct MacroFact {
    #[serde(flatten)]
    pub call: MacroFrame,
    pub reference: String,
    #[serde(rename = "in", skip_serializing_if = "Option::is_none")]
    pub enclosing: Option<String>,
    pub inputs: Vec<MacroInputFact>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub backtrace: Vec<MacroFrame>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expansion: Option<String>,
}

pub(super) fn collect(
    index: &mut FileIndex<'_>,
    typed: &TypedProgram,
    query: &InspectQuery,
    matches_profile: &impl Fn(Option<DefinitionId>) -> bool,
) -> Vec<MacroFact> {
    let mut facts = Vec::new();
    let render = query
        .includes
        .iter()
        .flat_map(|value| value.split(','))
        .any(|s| s.trim() == "expansions");
    for file in typed.hir.files() {
        if file.macro_expansions().is_empty()
            || typed.hir.is_embedded_stdlib_file(file.id)
            || !index.file_matches_filter(file.id, &query.files)
        {
            continue;
        }
        let definitions = typed.hir.macro_definitions(file);
        let frame = |index: &mut FileIndex<'_>, entry: &MacroExpansion| -> Option<MacroFrame> {
            let declaration = entry
                .definition
                .or_else(|| definitions.get(&entry.path).copied());
            Some(MacroFrame {
                name: entry.path.clone(),
                loc: index.format_authored_span(entry.invocation)?,
                definition: declaration.and_then(|span| index.format_authored_span(span)),
            })
        };
        for (entry, output) in file.macro_expansions().iter().zip(file.macro_outputs()) {
            if !index.authored_matches_at(entry.invocation, &query.at)
                && !index.authored_matches_at(entry.reference, &query.at)
            {
                continue;
            }
            let enclosing = output.and_then(|span| find_enclosing_fn(typed, span));
            if !matches_profile(enclosing) {
                continue;
            }
            let enclosing = enclosing.map(|id| display_symbol_name(typed, id));
            if !symbol_matches_filter(&entry.path, &entry.path, &query.symbols)
                && !enclosing
                    .as_ref()
                    .is_some_and(|name| symbol_matches_filter(name, name, &query.symbols))
            {
                continue;
            }
            let Some(call) = frame(index, entry) else {
                continue;
            };
            let Some(reference) = index.format_authored_span(entry.reference) else {
                continue;
            };
            let mut order = 0;
            let inputs = entry
                .inputs
                .iter()
                .filter_map(|input| {
                    let evaluation_order = (input.mode == MacroInputMode::Strict).then(|| {
                        order += 1;
                        order
                    });
                    Some(MacroInputFact {
                        name: input.name.clone(),
                        mode: input.mode.name(),
                        loc: index.format_authored_span(input.span)?,
                        evaluation_order,
                    })
                })
                .collect();
            let mut backtrace = Vec::new();
            let mut parent = entry.parent;
            while let Some(ancestor) = parent.and_then(|id| file.macro_expansions().get(id)) {
                if let Some(frame) = frame(index, ancestor) {
                    backtrace.push(frame);
                }
                parent = ancestor.parent;
            }
            let expansion = render.then(|| {
                output
                    .and_then(|span| file.source_text().get(span.start..span.end))
                    .unwrap_or_default()
                    .to_owned()
            });
            facts.push((
                entry.invocation,
                MacroFact {
                    call,
                    reference,
                    enclosing,
                    inputs,
                    backtrace,
                    expansion,
                },
            ));
        }
    }
    facts.sort_by_key(|(span, _)| *span);
    facts.into_iter().map(|(_, fact)| fact).collect()
}
