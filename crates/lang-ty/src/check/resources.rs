//! Retained macro templates are not executed when their module is checked.
//! Register their literal resource reads and static references before the
//! interface is sealed, using the same resolver and loader as a live call.
use std::collections::{BTreeMap, HashSet};

use lang_hir::{DefinitionId, File, Intrinsic, Program};
use lang_source::span::{FileId, Span};
use lang_syntax::{
    macro_syntax::MacroExpression,
    parser::{self, FileKind},
    syntax::{Ast, Expr, Pattern, StmtKind, Visibility},
};

use super::Checker;
use crate::{Value, eval::Signal};

type References = BTreeMap<Span, Vec<(Span, DefinitionId)>>;

struct Read {
    text: bool,
    path: String,
    literal: Span,
    callee: Span,
}

fn literal_reads(
    hir: &Program,
    ast: &Ast,
    resolve: impl Fn(&lang_syntax::syntax::Path) -> Option<DefinitionId>,
    reads: &mut Vec<Read>,
) {
    for expression in ast.expressions() {
        let Expr::Call { callee, args } = &expression.value else {
            continue;
        };
        let Expr::Path(callee) = &ast.expr(*callee).value else {
            continue;
        };
        let Some(intrinsic @ (Intrinsic::MetaEmbedStr | Intrinsic::MetaEmbedBytes)) =
            resolve(callee).and_then(|id| hir.intrinsic(id))
        else {
            continue;
        };
        let [argument] = args.as_slice() else {
            continue;
        };
        let node = ast.expr(argument.value);
        if let Expr::Literal(literal) = &node.value
            && let Ok(Value::Str(path)) = crate::value::literal(literal)
        {
            reads.push(Read {
                text: intrinsic == Intrinsic::MetaEmbedStr,
                path,
                literal: node.span,
                callee: callee.span,
            });
        }
    }
}

/// An identifier bound by a preceding let in the containing block is not
/// a reference to a same-named private value in the module.
fn bindings(tree: &Ast) -> BTreeMap<&str, Vec<std::ops::Range<usize>>> {
    let names = tree
        .patterns()
        .filter_map(|pattern| match &pattern.value {
            Pattern::Binding(_, name) => Some((name.span.start, name.value.as_str())),
            _ => None,
        })
        .collect::<BTreeMap<_, _>>();
    let mut locals = BTreeMap::<_, Vec<_>>::new();
    if !names.is_empty() {
        for block in tree.expressions() {
            let Expr::Block { statements, .. } = &block.value else {
                continue;
            };
            for &item in statements {
                let node = tree.stmt(item);
                let StmtKind::Binding(binding) = &node.value.kind else {
                    continue;
                };
                let span = tree.pattern(binding.pattern).span;
                for (_, &name) in names.range(span.start..span.end) {
                    locals
                        .entry(name)
                        .or_default()
                        .push(node.span.end..block.span.end);
                }
            }
        }
    }
    locals
}

fn templates(hir: &Program, file: &File, edges: &mut References, reads: &mut Vec<Read>) {
    for statement in file.ast.statements() {
        let StmtKind::Macro(definition) = &statement.value.kind else {
            continue;
        };
        if statement.value.visibility != Visibility::Public {
            continue;
        }
        let Ok(body) = parser::parse_macro_group(file.source(), &definition.body) else {
            continue;
        };
        // Direct calls in the generator and free names in the returned
        // template share the definition's lexical scope.
        let implementation = bindings(&body);
        let mut collect = |tree: &Ast, opaque: &[Span]| {
            let local = bindings(tree);
            let mut targets = BTreeMap::new();
            for node in tree.expressions() {
                let Expr::Path(path) = &node.value else {
                    continue;
                };
                let Some(segment) = path.segments.first() else {
                    continue;
                };
                let head = &segment.name.value;
                if definition
                    .parameters
                    .iter()
                    .any(|param| &param.name.value == head)
                    || opaque
                        .iter()
                        .any(|span| span.start <= node.span.start && node.span.end <= span.end)
                    || [&implementation, &local].iter().any(|scope| {
                        scope.get(head.as_str()).is_some_and(|ranges| {
                            ranges.iter().any(|range| range.contains(&node.span.start))
                        })
                    })
                {
                    continue;
                }
                if let Some(target) = hir.resolve_template_path(path) {
                    targets.insert(path.span, target);
                    edges
                        .entry(statement.span)
                        .or_default()
                        .push((path.span, target));
                }
            }
            literal_reads(hir, tree, |path| targets.get(&path.span).copied(), reads);
        };
        let opaque = parser::opaque_macro_inputs(&body);
        collect(&body, &opaque);
        for node in body.expressions() {
            if let Expr::Macro(expression) = &node.value
                && let MacroExpression::Template(group) = expression.as_ref()
                && !opaque
                    .iter()
                    .any(|span| span.start <= node.span.start && node.span.end <= span.end)
                && let Ok(template) = parser::parse_macro_group(file.source(), group)
            {
                collect(&template, &parser::opaque_macro_inputs(&template));
            }
        }
    }
}

/// A static helper can be used only by an exported template. Follow that
/// closure without forcing private resources in unrelated declarations.
fn helper_reads(hir: &Program, edges: &References, reads: &mut Vec<Read>) {
    let mut pending = edges
        .values()
        .flatten()
        .map(|(_, id)| *id)
        .collect::<Vec<_>>();
    let mut seen = HashSet::new();
    let mut helpers = BTreeMap::<FileId, Vec<Span>>::new();
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            continue;
        }
        let def = hir.definition(id);
        let Some(item) = def.stmt else { continue };
        if def.name.span.file == FileId::BUILTIN {
            continue;
        }
        let file = hir.file(def.name.span.file);
        if file.kind != FileKind::Module || hir.is_stdlib_file(file.id) {
            continue;
        }
        let statement = file.ast.stmt(item);
        match &statement.value.kind {
            StmtKind::Function(f) if f.is_meta => {}
            StmtKind::Binding(b) if b.is_meta => {}
            _ => continue,
        }
        helpers.entry(file.id).or_default().push(statement.span);
        pending.extend(
            hir.references_within(statement.span)
                .map(|(_, target)| target),
        );
    }
    for (file, bodies) in helpers {
        literal_reads(
            hir,
            &hir.file(file).ast,
            |path| {
                let id = hir.resolve(path.span)?.definition()?;
                if !matches!(
                    hir.intrinsic(id),
                    Some(Intrinsic::MetaEmbedStr | Intrinsic::MetaEmbedBytes)
                ) {
                    return None;
                }
                bodies
                    .iter()
                    .any(|span| span.start <= path.span.start && path.span.end <= span.end)
                    .then_some(id)
            },
            reads,
        );
    }
}

impl Checker<'_> {
    pub(super) fn macro_resources(&mut self) -> References {
        let mut edges = References::new();
        let mut reads = Vec::new();
        for file in self
            .hir
            .files()
            .filter(|file| file.kind == FileKind::Module && !self.hir.is_stdlib_file(file.id))
        {
            templates(self.hir, file, &mut edges, &mut reads);
        }
        helper_reads(self.hir, &edges, &mut reads);
        for read in reads {
            if self.staging.embedded_resources.contains_key(&read.literal) {
                continue;
            }
            if let Err(Signal::CompileError {
                code,
                span,
                message,
            }) = self.eval_embed_resource(read.text, &read.path, read.literal, read.callee)
            {
                self.error(code, span, message);
            }
        }
        edges
    }
}
