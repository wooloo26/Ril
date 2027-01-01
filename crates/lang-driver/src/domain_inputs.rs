//! Infer domain inputs in a disposable copy of the caller's environment.
//! The result is layout metadata. Only the subsequently expanded program
//! supplies diagnostics, runtime operations, or proof certificates.

use std::collections::{BTreeMap, BTreeSet};

use lang_access::iface::Export;
use lang_hir::{File, domain::ProbeInput};
use lang_session::VirtualPackage;
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{Expr, ExprId, StmtKind};
use lang_ty::{BoundExpr, ImportedTypeMeta, Ty, TypeRefinement, TypedProgram, Value};

use super::{PreparedInputs, build_imported_tables};

pub(super) struct Context<'a> {
    pub package_names: &'a BTreeMap<String, String>,
    pub resources: &'a lang_hir::ResourceContext,
    pub imports: &'a BTreeMap<String, Export>,
    pub must_consume: &'a BTreeSet<String>,
    pub must_consume_params: &'a BTreeMap<String, Vec<usize>>,
    pub type_meta: &'a BTreeMap<String, ImportedTypeMeta>,
}

impl<'a> From<&'a PreparedInputs> for Context<'a> {
    fn from(prepared: &'a PreparedInputs) -> Self {
        Self {
            package_names: &prepared.package_names,
            resources: &prepared.resources,
            imports: &prepared.imports,
            must_consume: &prepared.must_consume_types,
            must_consume_params: &prepared.must_consume_params,
            type_meta: &prepared.type_meta,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct ValueType {
    width: Option<usize>,
    required_width: Option<usize>,
}

impl ValueType {
    fn unsigned_width(ty: &Ty) -> Option<usize> {
        if !matches!(ty.base_ty(), Ty::Int) {
            return None;
        }
        ty.refinements().iter().find_map(|refinement| {
            let TypeRefinement::IntRange {
                lo: Some(BoundExpr::Const(0)),
                hi: Some(BoundExpr::Const(upper)),
                inclusive,
            } = refinement
            else {
                return None;
            };
            let size = u128::try_from(*upper).ok()? + u128::from(*inclusive);
            (size > 1 && size.is_power_of_two()).then(|| size.trailing_zeros() as usize)
        })
    }

    fn observed(program: &TypedProgram, file: &File, value: ExprId) -> Self {
        let expression = file.ast.expr(value);
        let Some(actual) = program.types.get(&expression.span) else {
            return Self::default();
        };
        if !matches!(actual.base_ty(), Ty::Int | Ty::Literal(Value::Int(_))) {
            return Self::default();
        }
        // Branch facts affect the minimum width only. Prefer the binding's
        // authoritative domain over a narrowed use of that same binding.
        let declared = if let Expr::Path(path) = &expression.value {
            program
                .hir
                .resolve(path.span)
                .and_then(|resolution| resolution.definition())
                .and_then(|definition| program.bindings.get(&definition))
                .unwrap_or(actual)
        } else {
            actual
        };
        let width = Self::unsigned_width(declared);
        let required_width = match program.proofs.expr_int_bounds.get(&expression.span) {
            Some(&(lower, upper)) if lower >= 0 && upper >= lower => {
                Some((i128::BITS - upper.leading_zeros()).max(1) as usize)
            }
            Some(_) => None,
            None => width,
        };
        Self {
            width,
            required_width,
        }
    }
}

#[derive(Default)]
struct Site {
    inputs: Vec<ProbeInput>,
    expressions: Vec<ExprId>,
}

struct Observation {
    position: usize,
    input: ProbeInput,
    value: ValueType,
    uninitialized: bool,
}

pub(super) fn resolve(
    package: &VirtualPackage,
    entry: FileId,
    files: &mut [File],
    context: Context<'_>,
) -> Vec<lang_source::diag::Diagnostic> {
    let contracts = super::template_constraints::prepare(package, entry, files, &context);
    if !contracts.is_empty() {
        return contracts;
    }
    let diagnostics = super::declared_layouts::prepare(package, entry, files, &context);
    for file in files.iter_mut() {
        lang_hir::domain::plan_independent_inputs(file, package.target, crate::domain_plan::build);
    }
    // A completed layout can determine the type of another input. Rebuild
    // the probe only after learning a new source slot, never on a blind retry.
    let mut known = BTreeSet::new();
    loop {
        let mut progress = false;
        let mut pending = false;
        for observation in observe(package, entry, files, &context) {
            let Observation {
                position,
                input,
                value,
                uninitialized,
            } = observation;
            let Some(file) = files.get_mut(position) else {
                continue;
            };
            if uninitialized {
                file.mark_uninitialized_input(input.invocation, input.index);
                continue;
            }
            if value.required_width.is_none() {
                pending = true;
                continue;
            }
            if known.insert((input.invocation, input.index)) {
                file.set_input_widths(
                    input.invocation,
                    input.index,
                    value.width,
                    value.required_width,
                );
                progress = true;
            }
        }
        if !pending || !progress {
            break;
        }
    }
    for file in files {
        file.set_domain_planner(crate::domain_plan::build);
    }
    diagnostics
}

fn observe(
    package: &VirtualPackage,
    entry: FileId,
    files: &[File],
    context: &Context<'_>,
) -> Vec<Observation> {
    let mut probes = Vec::new();
    let mut sites: BTreeMap<usize, BTreeMap<Span, Site>> = BTreeMap::new();
    for (position, file) in files.iter().enumerate() {
        let Ok(Some((probe, inputs))) =
            lang_hir::domain::probe(file, package.target, crate::domain_plan::build)
        else {
            continue;
        };
        for input in inputs {
            sites
                .entry(position)
                .or_default()
                .entry(input.invocation)
                .or_default()
                .inputs
                .push(input);
        }
        probes.push((position, probe));
    }
    if sites.is_empty() {
        return Vec::new();
    }
    let mut temporary = files.to_vec();
    for (position, probe) in probes {
        if let Some(file) = temporary.get_mut(position) {
            *file = probe;
        }
    }
    // Call the lower layers directly. Re-entering the driver would probe
    // recursively and risk publishing a speculative program to its cache.
    let (mut program, diagnostics) = lang_hir::lower_partial_with_packages(
        temporary,
        entry,
        package.target,
        context.package_names.clone(),
        package.dep_mounts.clone(),
    );
    let forward_references: Vec<_> = diagnostics
        .iter()
        .filter(|issue| issue.code == Some(lang_source::diag::Code::E0207))
        .filter_map(|issue| issue.primary)
        .collect();
    program.target_triple = package.triple.clone();
    program.set_resource_context(context.resources.clone());
    let imports = build_imported_tables(
        &program,
        context.imports,
        context.must_consume,
        context.must_consume_params,
        context.type_meta,
    );
    let (typed, _) = lang_ty::check_partial_with_imports(program, package.budget, imports);
    let mut observations = Vec::new();
    for (position, mut requests) in sites {
        let Some(original) = files.get(position) else {
            continue;
        };
        let file = typed.hir.file(original.id);
        // A preceding ordinary macro can move every temporary expression.
        // Recover the bindings by invocation and source order, never by name.
        for statement in file.ast.statements() {
            if let StmtKind::Binding(binding) = &statement.value.kind
                && let Some(value) = binding.value
                && let Some(site) = requests.get_mut(&file.authored_span(statement.span))
            {
                site.expressions.push(value);
            }
        }
        for mut site in requests.into_values() {
            if site.inputs.len() != site.expressions.len() {
                continue;
            }
            site.expressions
                .sort_by_key(|&value| file.ast.expr(value).span.start);
            for (input, value) in site.inputs.into_iter().zip(site.expressions) {
                // Forward and self references cannot gain a type in a later
                // round. Preserve only this dependency status. Final lowering
                // diagnoses it on the original operand.
                let uninitialized = forward_references.iter().any(|span| {
                    span.file == input.expression.file
                        && input.expression.start <= span.start
                        && span.end <= input.expression.end
                });
                observations.push(Observation {
                    position,
                    input,
                    value: ValueType::observed(&typed, file, value),
                    uninitialized,
                });
            }
        }
    }
    observations
}

#[cfg(test)]
mod tests {
    use super::*;
    use lang_session::Unit;
    use lang_syntax::{
        lexer,
        parser::{self, FileKind},
    };

    fn inspect(source: &str) -> Result<Vec<ValueType>, String> {
        let mut package = VirtualPackage::new(Unit::Lib);
        package.entry = "pkg/lib.ril".into();
        package.insert(package.entry.clone(), source.as_bytes().to_vec());
        inspect_package(&package)
    }

    fn inspect_package(package: &VirtualPackage) -> Result<Vec<ValueType>, String> {
        let prepared = crate::prepare_inputs(package, None);
        let entry = prepared.entry.ok_or("missing entry")?;
        let mut files = Vec::new();
        for item in &prepared.valid {
            let kind = if item.from_interface {
                FileKind::Interface
            } else {
                FileKind::Module
            };
            let source = prepared.sources.get(item.id).ok_or("missing source")?;
            let tokens = lexer::lex(source).map_err(|error| error.to_string())?;
            let ast = parser::parse(source, &tokens, kind).map_err(|error| error.to_string())?;
            let mut file = File::new(source.clone(), kind, ast, tokens);
            file.set_expansion_budget(package.budget);
            files.push(file);
        }
        Ok(observe(package, entry, &files, &(&prepared).into())
            .into_iter()
            .map(|observation| observation.value)
            .collect())
    }

    fn unsigned(width: usize) -> ValueType {
        ValueType {
            width: Some(width),
            required_width: Some(width),
        }
    }

    #[test]
    fn named_and_inline_inputs_follow_bindings_and_source_order() -> Result<(), String> {
        let inputs = inspect(
            r"
type Byte = U8
fn combine(byte: Byte, word: U16) -> int {
    let first = macro(bits(byte) { byte })
    let second = macro(bits { {word} })
    macro(bits(high: word, low: byte) { high | low })
}
",
        )?;
        assert_eq!(
            inputs,
            [unsigned(8), unsigned(16), unsigned(16), unsigned(8)]
        );
        Ok(())
    }

    #[test]
    fn narrowing_changes_only_the_required_width() -> Result<(), String> {
        let inputs = inspect(
            r"
fn nibble(value: U8) -> int {
    if in(value, 0..16) { macro(bits { {value}:4 }) } else { 0 }
}
fn checked(value: int) -> int {
    if in(value, 0..16) { macro(bits { {value}:4 }) } else { 0 }
}
",
        )?;
        assert_eq!(
            inputs,
            [
                ValueType {
                    width: Some(8),
                    required_width: Some(4)
                },
                ValueType {
                    width: None,
                    required_width: Some(4)
                },
            ]
        );
        Ok(())
    }

    #[test]
    fn nominal_values_and_arbitrary_integers_have_no_implicit_width() -> Result<(), String> {
        let inputs = inspect(
            r"
type nom Byte(U8)
fn pick(value: Byte, integer: int, signed: I8) -> int {
    macro(bits { {value} | {value._} | {integer} | {signed} })
}
",
        )?;
        assert_eq!(
            inputs,
            [
                ValueType::default(),
                unsigned(8),
                ValueType::default(),
                ValueType::default()
            ]
        );
        Ok(())
    }

    #[test]
    fn domain_function_uses_the_declared_parameters() -> Result<(), String> {
        let inputs = inspect(
            r"
macro(bits) fn combine(left: U32, right: U64) -> int {
    left | right
}
",
        )?;
        assert_eq!(inputs, [unsigned(32), unsigned(64)]);
        Ok(())
    }

    #[test]
    fn ordinary_expansion_does_not_shift_or_capture_input_bindings() -> Result<(), String> {
        let inputs = inspect(
            r"
quote fn identity(value: U16) -> U16 { value }
fn packed(input_0: U8, word: U16) -> int {
    let moved = macro(identity(word))
    macro(bits(upper: moved, lower: input_0) { upper | lower | {input_0} | {word} })
}
",
        )?;
        assert_eq!(
            inputs,
            [unsigned(16), unsigned(8), unsigned(8), unsigned(16)]
        );
        Ok(())
    }

    #[test]
    fn explicit_widths_use_the_current_range_even_when_no_natural_width_exists()
    -> Result<(), String> {
        let inputs = inspect(
            r"
fn fields(value: 0..100, index: 1..=31, flags: 0..16) -> int {
    macro(bits { {value}:7 | {index}:5 | {flags} | {0}:1 })
}
",
        )?;
        assert_eq!(
            inputs,
            [
                ValueType {
                    width: None,
                    required_width: Some(7)
                },
                ValueType {
                    width: None,
                    required_width: Some(5)
                },
                unsigned(4),
                ValueType {
                    width: None,
                    required_width: Some(1)
                },
            ]
        );
        Ok(())
    }

    #[test]
    fn widths_in_calls_and_projections_survive_separate_compilation() -> Result<(), String> {
        let mut library = VirtualPackage::new(Unit::Lib);
        library.entry = "pkg/fields.ril".into();
        library.insert(
            library.entry.clone(),
            b"pub type Header = .{ value: U8 }\npub fn word() -> U16 { 1000 }\n".to_vec(),
        );
        let interface = crate::Driver
            .interface(&library)
            .map_err(|errors| format!("{errors:?}"))?;
        let mut consumer = VirtualPackage::new(Unit::Lib);
        consumer.entry = "pkg/client.ril".into();
        consumer.insert(
            "dep/fields.rili".into(),
            interface.encode().map_err(|error| error.to_string())?,
        );
        consumer.insert(consumer.entry.clone(), b"use dep/fields\nfn combine(header: Fields::Header) -> int { macro(bits { {Fields::word()} | {header.value} }) }".to_vec());
        assert_eq!(inspect_package(&consumer)?, [unsigned(16), unsigned(8)]);
        Ok(())
    }

    #[test]
    fn probes_preserve_invalidations_and_shadowed_names() -> Result<(), String> {
        let inputs = inspect(
            r"
fn gather(value: U8, other: U32, input: int) -> int {
    let outer = macro(bits { {value} })
    let inner = {
        let value = other
        macro(bits(value) { value })
    }
    var position = input
    if in(position, 0..16) {
        position = -1
        macro(bits { {position}:4 })
    } else { 0 }
}
",
        )?;
        assert_eq!(inputs, [unsigned(8), unsigned(32), ValueType::default()]);
        Ok(())
    }

    #[test]
    fn production_and_editor_checks_share_widths_but_not_probe_errors() {
        let compiler = crate::Driver.incremental(crate::CompileOptions::default());
        let mut package = VirtualPackage::new(Unit::Lib);
        package.entry = "pkg/inputs.ril".into();
        package.insert(
            package.entry.clone(),
            b"pub fn read(value: U8) -> U8 { macro(bits { {value} }) }".to_vec(),
        );
        for diagnostics in [
            compiler
                .check(&package, crate::Stage::Access)
                .result
                .diagnostics,
            compiler
                .analyze_partial_upto(&package, crate::Stage::Type)
                .diagnostics,
            compiler.analyze_partial(&package).diagnostics,
            compiler.analyze_partial_ephemeral(&package).diagnostics,
        ] {
            assert!(diagnostics.is_empty(), "{diagnostics:?}");
        }
        package.insert(
            package.entry.clone(),
            b"pub fn read(value: int) -> U8 { macro(bits { {value} }) }".to_vec(),
        );
        for diagnostics in [
            compiler
                .check(&package, crate::Stage::Access)
                .result
                .diagnostics,
            compiler
                .analyze_partial_upto(&package, crate::Stage::Type)
                .diagnostics,
            compiler.analyze_partial_ephemeral(&package).diagnostics,
        ] {
            assert!(
                diagnostics
                    .iter()
                    .any(|error| error.code == Some(lang_source::diag::Code::E0832)),
                "{diagnostics:?}"
            );
        }
    }

    #[test]
    fn changing_the_budget_cannot_reuse_a_previous_plan() {
        let compiler = crate::Driver.incremental(crate::CompileOptions::default());
        let mut package = VirtualPackage::new(Unit::Lib);
        package.entry = "pkg/layout.ril".into();
        package.insert(package.entry.clone(), b"pub fn unpack(value: U8) -> (0..2, 0..8, 0..16) { macro(bits(value) { value -> 1 | 3 | 4 }) }".to_vec());
        let checked = compiler.check(&package, crate::Stage::Access);
        assert!(
            checked.result.diagnostics.is_empty(),
            "{:?}",
            checked.result.diagnostics
        );
        package.budget = Some(1);
        let checked = compiler.check(&package, crate::Stage::Access);
        assert!(
            checked
                .result
                .diagnostics
                .iter()
                .any(|error| error.code == Some(lang_source::diag::Code::E0811)),
            "{:?}",
            checked.result.diagnostics
        );
    }
}
