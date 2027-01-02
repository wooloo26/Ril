//! Evaluate structural constraints before the first template is expanded.
//! This pass enters ordinary HIR and static type checking directly. It never
//! re-enters the driver. Only errors inside independent template contracts
//! are reported from the provisional program.

use lang_hir::{File, TemplateArgument, TemplateData, TemplateInput};
use lang_session::VirtualPackage;
use lang_source::span::FileId;
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    macro_syntax::TEMPLATE_SHAPES,
    syntax::{Expr, StmtKind},
};
use lang_ty::Value;
use std::{collections::BTreeMap, sync::Arc};

use super::{build_imported_tables, domain_inputs::Context};

fn contains(outer: Span, inner: Span) -> bool {
    outer.file == inner.file && outer.start <= inner.start && inner.end <= outer.end
}

/// Only expressions projected from generator definitions may be executed.
/// A callback at a call site can have a syntactically identical binding while
/// still waiting for its enclosing type function to be instantiated.
fn data_operands(
    typed: &lang_ty::TypedProgram,
    files: &[File],
    contracts: &[Span],
) -> BTreeMap<Span, lang_syntax::syntax::ExprId> {
    let mut operands = BTreeMap::new();
    for source in files {
        let ranges: Vec<_> = source
            .ast
            .statements()
            .filter_map(|node| {
                let StmtKind::Macro(definition) = &node.value.kind else {
                    return None;
                };
                (!definition.is_template && contracts.contains(&node.span)).then_some(node.span)
            })
            .collect();
        let file = typed.hir.file(source.id);
        let ast = &file.ast;
        for (_, locals) in file.static_blocks() {
            for &id in locals {
                if let StmtKind::Expr(tail) = ast.stmt(id).value.kind {
                    let selector = match &ast.expr(tail).value {
                        Expr::If { condition, .. } => condition.as_single_expr(),
                        Expr::Match { value, .. } => Some(*value),
                        _ => None,
                    };
                    if let Some(value) = selector {
                        operands.insert(file.token_source(ast.expr(value).span), value);
                    }
                    continue;
                }
                if let StmtKind::Binding(binding) = &ast.stmt(id).value.kind
                    && let Some(value) = binding.value
                {
                    // The provisional copy erases some quote wrappers, so
                    // a structural helper may look like an ordinary function
                    // here. Leave that call and its dependents to expansion.
                    if let Expr::Call { callee, .. } = &ast.expr(value).value
                        && let Expr::Path(path) = &ast.expr(*callee).value
                    {
                        let target = typed
                            .hir
                            .resolve(path.span)
                            .and_then(|item| item.definition())
                            .map(|id| typed.hir.definition(id).name.span);
                        if target
                            .is_none_or(|name| contracts.iter().any(|&scope| contains(scope, name)))
                        {
                            break;
                        }
                    }
                    operands.insert(file.token_source(ast.expr(value).span), value);
                }
            }
        }
        if ranges.is_empty() {
            continue;
        }
        let bindings = ast.statements().filter_map(|node| match &node.value.kind {
            StmtKind::Binding(binding) => binding.value,
            _ => None,
        });
        let conditions = ast.expressions().filter_map(|node| match &node.value {
            Expr::If { condition, .. } => condition.as_single_expr(),
            _ => None,
        });
        for id in bindings.chain(conditions) {
            let span = file.token_source(ast.expr(id).span);
            if ranges.iter().any(|&range| contains(range, span)) {
                operands.insert(span, id);
            }
        }
    }
    operands
}

fn descriptors() -> [Value; TEMPLATE_SHAPES.len()] {
    TEMPLATE_SHAPES.map(|(kind, minimum, can_append)| {
        Value::Record(
            [
                ("kind".into(), Value::Tag(kind.into(), Vec::new())),
                ("minimum".into(), Value::Int(minimum.into())),
                ("can_append".into(), Value::Bool(can_append)),
            ]
            .into(),
        )
    })
}

pub(super) fn prepare(
    package: &VirtualPackage,
    entry: FileId,
    files: &mut [File],
    context: &Context<'_>,
) -> Vec<Diagnostic> {
    let helpers = files.iter().any(|file| {
        !file.path.starts_with("std")
            && file.ast.statements().any(|item| {
                matches!(&item.value.kind, StmtKind::Macro(_))
                    || matches!(&item.value.kind,StmtKind::Function(function) if function.is_meta)
            })
    });
    let calls = files.iter().any(|file| {
        file.ast
            .expressions()
            .any(|node| matches!(node.value, Expr::Macro(_)))
    });
    let contracts = files.iter().any(|file| {
        file.ast
            .statements()
            .any(|node| matches!(&node.value.kind, StmtKind::Macro(_)))
    });
    let blocks = files.iter().any(|file| {
        file.ast.expressions().any(|node| {
            let Expr::Macro(expression) = &node.value else {
                return false;
            };
            matches!(
                expression.as_ref(),
                lang_syntax::macro_syntax::MacroExpression::Block(_)
            ) || expression
                .block_prefix(&file.ast)
                .is_some_and(|prefix| !prefix.is_empty())
        })
    });
    if !contracts
        && !blocks
        && (!calls || (!helpers && !files.iter().any(File::imports_structural_helpers)))
    {
        return Vec::new();
    }
    let mut spans = Vec::new();
    let mut probes = Vec::with_capacity(files.len());
    for file in files.iter() {
        match file.template_contracts() {
            Ok((probe, ranges)) => {
                probes.push(probe);
                spans.extend(ranges);
            }
            Err(error) => return vec![error],
        }
    }
    let (mut program, mut diagnostics) = lang_hir::lower_partial_with_packages(
        probes,
        entry,
        package.target,
        context.package_names.clone(),
        package.dep_mounts.clone(),
    );
    program.target_triple = package.triple.clone();
    program.set_resource_context(context.resources.clone());
    let imports = build_imported_tables(
        &program,
        context.imports,
        context.must_consume,
        context.must_consume_params,
        context.type_meta,
    );
    let (typed, errors) = lang_ty::check_partial_with_imports(program, package.budget, imports);
    diagnostics.extend(errors);
    let operands = data_operands(&typed, files, &spans);
    // The probe has no knowledge of generated declarations or of the caller's
    // path conditions. Report only intrinsic declaration errors from its body.
    diagnostics.retain(|issue| {
        // The provisional function checks quoted runtime code. Its static
        // operands can call meta functions and index arrays whose lengths
        // become known only when invoked. The static evaluator enforces both
        // obligations on the actual inputs. Retain all other operand errors.
        if issue
            .primary
            .is_some_and(|point| operands.keys().any(|&site| contains(site, point)))
        {
            return !matches!(issue.code, Some(Code::E0810 | Code::E0362));
        }
        matches!(
            issue.code,
            Some(
                Code::E0204
                    | Code::E0301
                    | Code::E0314
                    | Code::E0306
                    | Code::E0327
                    | Code::E0340
                    | Code::E0352
                    | Code::E0303
                    | Code::E0364
            )
        ) && issue.primary.is_some_and(|point| {
            spans.iter().any(|span| {
                point.file == span.file && point.start >= span.start && point.end <= span.end
            })
        })
    });
    for issue in &mut diagnostics {
        let Some(span) = issue.primary else { continue };
        let ast = &typed.hir.file(span.file).original().ast;
        // The ordinary checker reports a return mismatch on the block. A
        // template author can fix the tail expression directly.
        if let Some(Expr::Block { statements, .. }) = ast
            .expressions()
            .find(|expr| expr.span == span)
            .map(|expr| &expr.value)
            && let Some(&last) = statements.last()
            && let StmtKind::Expr(value) = ast.stmt(last).value.kind
        {
            issue.primary = Some(ast.expr(value).span);
        }
    }
    if !calls {
        return diagnostics;
    }
    // The descriptor has a nominal kind. Structural equality of variant
    // spellings alone must not allow a record from another module to bind.
    let descriptor = typed.hir.module_scopes().find_map(|(path, scope)| {
        if path != std::path::Path::new("std/macro") {
            return None;
        }
        typed
            .hir
            .scope_entries(scope)
            .into_iter()
            .find_map(|(name, resolution, _)| {
                let definition = resolution.definition()?;
                (name == "Shape" && typed.hir.definition(definition).scope == scope)
                    .then_some(definition)
            })
    });
    let constraints = descriptor
        .map(|descriptor| typed.template_constraints(descriptor, &descriptors()))
        .unwrap_or_default();
    let signatures = Signatures {
        program: Arc::new(typed),
        operands: Arc::new(operands),
        diagnostics: diagnostics.clone().into(),
    };
    for file in files {
        if file
            .ast
            .expressions()
            .any(|node| matches!(node.value, Expr::Macro(_)))
        {
            {
                let signatures = signatures.clone();
                file.bind_static_evaluator(
                    signatures.clone(),
                    move |call, arguments, remaining| {
                        let site = call.site;
                        let types = call
                            .types
                            .iter()
                            .map(|&ty| {
                                signatures
                                    .type_in(call.file, call.tree, ty, &call.bindings)
                                    .ok_or_else(|| {
                                        Diagnostic::error(
                                            Code::E0306,
                                            call.file.token_source(call.tree.ty(ty).span),
                                            "cannot resolve this static helper type argument",
                                        )
                                    })
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        let arguments = arguments
                            .into_iter()
                            .map(|argument| signatures.static_input(&call, argument))
                            .collect::<Result<Vec<_>, Diagnostic>>()?;
                        let result = signatures
                            .program
                            .evaluate_template_helper_with_types(
                                site,
                                call.path,
                                &types,
                                Some(call.file),
                                arguments,
                                remaining,
                            )
                            .map_err(|issues| {
                                issues.into_iter().next().unwrap_or_else(|| {
                                    Diagnostic::error(
                                        Code::E0814,
                                        site,
                                        "static helper evaluation failed",
                                    )
                                })
                            })?;
                        from_static(site, result)
                    },
                );
            }
            for &(guard, accepted) in &constraints {
                file.set_template_constraint(guard, accepted);
            }
        }
    }
    diagnostics
}

fn to_static(value: TemplateData) -> Value {
    match value {
        TemplateData::Integer(value) => Value::Int(value),
        TemplateData::String(value) => Value::Str(value),
        TemplateData::Boolean(value) => Value::Bool(value),
        TemplateData::Tuple(items) => Value::Tuple(items.into_iter().map(to_static).collect()),
        TemplateData::Sequence(items) => Value::Array(items.into_iter().map(to_static).collect()),
        TemplateData::Record(fields) => Value::Record(
            fields
                .into_iter()
                .map(|(name, value)| (name, to_static(value)))
                .collect(),
        ),
    }
}

fn from_static(site: Span, value: Value) -> Result<TemplateData, Diagnostic> {
    Ok(match value {
        Value::Int(value) => TemplateData::Integer(value),
        Value::Str(value) => TemplateData::String(value),
        Value::Bool(value) => TemplateData::Boolean(value),
        Value::Tuple(items) => TemplateData::Tuple(
            items
                .into_iter()
                .map(|item| from_static(site, item))
                .collect::<Result<_, _>>()?,
        ),
        Value::Array(items) => TemplateData::Sequence(
            items
                .into_iter()
                .map(|item| from_static(site, item))
                .collect::<Result<_, _>>()?,
        ),
        Value::Record(fields) => TemplateData::Record(
            fields
                .into_iter()
                .map(|(key, value)| from_static(site, value).map(|value| (key, value)))
                .collect::<Result<_, _>>()?,
        ),
        _ => {
            return Err(Diagnostic::error(
                Code::E0816,
                site,
                "expected ordinary template data",
            ));
        }
    })
}

#[derive(Clone)]
struct Signatures {
    program: Arc<lang_ty::TypedProgram>,
    operands: Arc<BTreeMap<Span, lang_syntax::syntax::ExprId>>,
    diagnostics: Arc<[Diagnostic]>,
}

impl Signatures {
    fn static_input(
        &self,
        call: &lang_hir::TemplateCall<'_>,
        input: TemplateInput,
    ) -> Result<Value, Diagnostic> {
        let (view, contract) = match input {
            TemplateInput::Data(data) => return Ok(to_static(data)),
            TemplateInput::Inferred(view, invocation) => {
                let contract = self
                    .program
                    .observed_input_type(view.authored(call.file))
                    .ok_or_else(|| {
                        Diagnostic::error(
                            Code::E0344,
                            invocation,
                            "cannot infer the observed input's type before expansion",
                        )
                        .with_label(call.site, "the static helper requires a concrete type")
                    })?;
                (view, contract)
            }
            TemplateInput::Quoted(ty, view) => {
                // The contract belongs to the original input, even when
                // another generator shadows a type parameter of its own.
                let outer = call.bindings.get(..1).unwrap_or_default();
                let contract = self
                    .type_in(call.file, &call.file.ast, ty, outer)
                    .ok_or_else(|| {
                        Diagnostic::error(
                            Code::E0344,
                            call.site,
                            "cannot infer the observed input's type",
                        )
                    })?;
                (view, contract)
            }
        };
        Ok(Value::Observation(view, Some(Arc::new(contract))))
    }

    fn signature_type(&self, file: &File, ty: lang_syntax::syntax::TypeId) -> Option<lang_ty::Ty> {
        self.type_in(file, &file.ast, ty, &[])
    }

    fn type_in(
        &self,
        file: &File,
        tree: &lang_syntax::syntax::Ast,
        ty: lang_syntax::syntax::TypeId,
        bindings: &[lang_hir::TemplateTypeBindings<'_>],
    ) -> Option<lang_ty::Ty> {
        use lang_syntax::syntax::Type;
        use lang_ty::Ty;
        let node = tree.ty(ty);
        let member = |ty| {
            self.type_in(file, tree, ty, bindings)
                .map(lang_ty::Member::plain)
        };
        let path = match &node.value {
            Type::Unit => return Some(Ty::Unit),
            Type::Array(storage, element) if storage.is_plain() => {
                return Some(Ty::Array(Box::new(member(*element)?)));
            }
            Type::Tuple(items) if items.iter().all(|(storage, _)| storage.is_plain()) => {
                return Some(Ty::Tuple(
                    items
                        .iter()
                        .map(|(_, ty)| member(*ty))
                        .collect::<Option<_>>()?,
                ));
            }
            Type::Record { fields, tail: None }
                if fields.iter().all(|field| field.storage.is_plain()) =>
            {
                return Some(Ty::Record(
                    fields
                        .iter()
                        .map(|field| Some((field.name.value.clone(), member(field.ty)?)))
                        .collect::<Option<_>>()?,
                    false,
                ));
            }
            Type::Named(path) => path,
            _ => return None,
        };
        let [name] = path.segments.as_slice() else {
            return self.named_type(file, path);
        };
        if name.arguments.is_empty()
            && let Some((frame, outer)) = bindings.split_last()
            && let Some(&(owner, argument)) = frame.get(name.name.value.as_str())
        {
            return self.type_in(file, owner, argument, outer);
        }
        match name.name.value.as_str() {
            "int" => Some(Ty::Int),
            "str" => Some(Ty::Str),
            "bool" => Some(Ty::Bool),
            "bytes" => Some(Ty::Bytes),
            "f64" => Some(Ty::F64),
            "f32" => Some(Ty::F32),
            _ => self.named_type(file, path),
        }
    }

    fn named_type(&self, file: &File, path: &lang_syntax::syntax::Path) -> Option<lang_ty::Ty> {
        use lang_syntax::syntax::{TypeDefinition, TypeKind};
        let program = &self.program.hir;
        let id = program.template_function(file.token_source(path.span), path)?;
        let definition = program.definition(id);
        let source = program.file(definition.name.span.file);
        let StmtKind::Type(decl) = &source.ast.stmt(definition.stmt?).value.kind else {
            return None;
        };
        if decl.kind == TypeKind::Alias
            && decl.generics.is_empty()
            && let TypeDefinition::Data(ty) = decl.definition
        {
            let (owner, ty) = program.resolve_alias_ty(source.id, ty);
            let ast = &program.file(owner).ast;
            if let Some(ty) = self.program.types.get(&ast.ty(ty).span)
                && !matches!(ty, lang_ty::Ty::Unknown)
            {
                return Some(ty.clone());
            }
            return self.program.template_alias_type(owner, ty);
        }
        // A nominal type's defining identity matters even if its unqualified
        // name and representation coincide with those from another package.
        if !decl.generics.is_empty() {
            return None;
        }
        let kind = match &decl.definition {
            TypeDefinition::Sum(_) => lang_ty::AdtKind::Sum,
            TypeDefinition::Data(_) | TypeDefinition::Unit if decl.kind == TypeKind::Nominal => {
                lang_ty::AdtKind::Nominal
            }
            _ => return None,
        };
        Some(lang_ty::Ty::Adt(Arc::new(lang_ty::Adt {
            definition: id,
            kind,
            rep_vis: decl.rep_vis,
            is_linear: decl.is_linear,
            defining_scope: definition.scope,
            visibility: definition.visibility,
            arguments: Vec::new(),
        })))
    }
}

impl Signatures {
    fn conforms(
        &self,
        file: &File,
        site: Span,
        ty: &lang_ty::Ty,
        item: &TemplateArgument<'_>,
    ) -> bool {
        use lang_syntax::macro_syntax::{FragmentKind, InputKind, MacroParameterType};
        use lang_syntax::syntax::Type;
        use lang_ty::Ty;
        match (ty, item) {
            (_, TemplateArgument::Data(data)) => {
                self.program
                    .template_accepts_value(site, ty, &to_static(data.clone()))
            }
            (Ty::Record(fields, false), TemplateArgument::Record(values)) => {
                fields.len() == values.len()
                    && fields.iter().all(|(name, field)| {
                        values
                            .get(name)
                            .is_some_and(|item| self.conforms(file, site, &field.ty, item))
                    })
            }
            (Ty::Tuple(fields), TemplateArgument::Tuple(values)) => {
                fields.len() == values.len()
                    && fields
                        .iter()
                        .zip(values)
                        .all(|(field, item)| self.conforms(file, site, &field.ty, item))
            }
            (Ty::Array(element), TemplateArgument::Array(items)) => items
                .iter()
                .all(|item| self.conforms(file, site, &element.ty, item)),
            (
                Ty::Fragment(FragmentKind::Expression, arguments),
                TemplateArgument::Quoted(input),
            ) => self
                .signature_type(file, *input)
                .is_some_and(|actual| arguments.first() == Some(&actual)),
            (Ty::Callable(expected), TemplateArgument::Callback(arity)) => {
                expected.parameters.len() == *arity
            }
            (Ty::Callable(expected), TemplateArgument::Named(generator)) => {
                if generator.parameters.len() != expected.parameters.len() {
                    return false;
                }
                for (input, parameter) in generator.parameters.iter().zip(&expected.parameters) {
                    let MacroParameterType::Input(input) = &input.ty else {
                        return false;
                    };
                    let expected_ty = match (&parameter.ty, input.kind) {
                        (Ty::Fragment(FragmentKind::Expression, args), InputKind::Quote) => {
                            args.first()
                        }
                        (ty, InputKind::Static) => Some(ty),
                        _ => None,
                    };
                    if expected_ty.is_none()
                        || self.signature_type(file, input.ty).as_ref() != expected_ty
                    {
                        return false;
                    }
                }
                let Ty::Fragment(kind, arguments) = &expected.result else {
                    return false;
                };
                match kind {
                    FragmentKind::View => false,
                    FragmentKind::Expression => self
                        .signature_type(file, generator.result)
                        .is_some_and(|ty| arguments.first() == Some(&ty)),
                    FragmentKind::Position(position) => {
                        let Type::Named(path) = &file.ast.ty(generator.result).value else {
                            return false;
                        };
                        let [_, member] = path.segments.as_slice() else {
                            return false;
                        };
                        file.ast.fragment_position(generator.result) == Some(*position)
                            && arguments.len() == member.arguments.len()
                            && arguments.iter().zip(&member.arguments).all(|(ty, arg)| {
                                arg.as_type_id()
                                    .and_then(|id| self.signature_type(file, id))
                                    .as_ref()
                                    == Some(ty)
                            })
                    }
                }
            }
            _ => false,
        }
    }
}

impl lang_hir::TemplateTypes for Signatures {
    fn same_input(
        &self,
        file: &File,
        actual: (&lang_syntax::syntax::Ast, lang_syntax::syntax::TypeId),
        expected: (&lang_syntax::syntax::Ast, lang_syntax::syntax::TypeId),
    ) -> Option<bool> {
        Some(
            self.type_in(file, actual.0, actual.1, &[])?
                == self.type_in(file, expected.0, expected.1, &[])?,
        )
    }
    fn satisfies_guard(
        &self,
        file: &File,
        argument: (&lang_syntax::syntax::Ast, lang_syntax::syntax::TypeId),
        guard: &lang_syntax::syntax::Path,
    ) -> bool {
        self.type_in(file, argument.0, argument.1, &[])
            .is_some_and(|ty| {
                self.program
                    .template_type_guard(file.token_source(guard.span), guard, ty)
            })
    }
    fn accepts_data(
        &self,
        file: &File,
        tree: &lang_syntax::syntax::Ast,
        expected: lang_syntax::syntax::TypeId,
        data: &TemplateArgument<'_>,
    ) -> Option<bool> {
        let ty = self.type_in(file, tree, expected, &[])?;
        Some(self.conforms(file, file.token_source(tree.ty(expected).span), &ty, data))
    }

    fn evaluate_data(
        &self,
        site: Span,
        lookup: &dyn Fn(&str) -> Option<TemplateData>,
        helpers: &mut std::collections::BTreeMap<Span, lang_syntax::syntax::Path>,
        remaining: &mut u64,
    ) -> Result<Option<TemplateData>, Diagnostic> {
        let Some(&id) = self.operands.get(&site) else {
            return Ok(None);
        };
        if let Some(error) = self
            .diagnostics
            .iter()
            .find(|issue| issue.primary.is_some_and(|point| contains(site, point)))
        {
            return Err(error.clone());
        }
        self.program
            .evaluate_template_operand(
                site,
                id,
                |name| lookup(name).map(to_static),
                helpers,
                remaining,
            )
            .and_then(|value| from_static(site, value))
            .map(Some)
    }

    fn select_data_arm(
        &self,
        site: Span,
        subject: TemplateData,
        lookup: &dyn Fn(&str) -> Option<TemplateData>,
        helpers: &mut std::collections::BTreeMap<Span, lang_syntax::syntax::Path>,
        remaining: &mut u64,
    ) -> Result<(usize, std::collections::BTreeMap<String, TemplateData>), Diagnostic> {
        let (index, bindings) = self.program.select_template_arm(
            site,
            to_static(subject),
            |name| lookup(name).map(to_static),
            helpers,
            remaining,
        )?;
        let data = bindings
            .into_iter()
            .map(|(key, value)| Ok((key, from_static(site, value)?)))
            .collect::<Result<_, Diagnostic>>()?;
        Ok((index, data))
    }
}

/// A projected operand or guard can report the declaration error again
/// during partial expansion. Keep independent errors from the caller.
pub(super) fn merge_expansion_errors(
    issues: &mut Vec<Diagnostic>,
    contracts: Vec<Diagnostic>,
    mut expansion: Vec<Diagnostic>,
) {
    if !contracts.is_empty() {
        expansion.retain(|error| {
            error.primary.is_none()
                || !contracts.iter().any(|declaration| {
                    declaration.code == error.code && declaration.primary == error.primary
                })
        });
    }
    issues.extend(contracts);
    issues.extend(expansion);
}

/// Partial analysis goes on to check generated code even if there was a
/// declaration error. Preserve independent caller diagnostics, and report
/// the same invalid contract only once, at its source.
pub(super) fn merge_type_errors(
    program: &lang_hir::Program,
    issues: &mut Vec<Diagnostic>,
    mut additional: Vec<Diagnostic>,
) {
    if !issues.is_empty() && !additional.is_empty() {
        let mut invalid = std::collections::BTreeSet::new();
        for file in program
            .files()
            .filter(|file| !file.macro_expansions().is_empty())
        {
            for call in file.macro_expansions() {
                let Some(definition) = call.definition else {
                    continue;
                };
                if !issues.iter().any(|error| {
                    error
                        .primary
                        .is_some_and(|span| span.file == definition.file)
                }) {
                    continue;
                }
                let Some(owner) = program.files().find(|file| file.id == definition.file) else {
                    continue;
                };
                let Some(decl)=owner.original().ast.statements().find(|stmt|
                    matches!(&stmt.value.kind,StmtKind::Macro(template) if template.name.span==definition)
                ) else {continue};
                for issue in issues.iter() {
                    if issue.primary.is_some_and(|point| {
                        point.file == decl.span.file
                            && decl.span.start <= point.start
                            && point.end <= decl.span.end
                    }) {
                        invalid.insert((call.invocation, issue.code));
                    }
                }
            }
        }
        additional.retain(|issue| {
            issue
                .primary
                .is_none_or(|span| !invalid.contains(&(span, issue.code)))
        });
    }
    issues.extend(additional);
}
