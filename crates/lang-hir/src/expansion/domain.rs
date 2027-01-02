use super::{File, Origin, Writer};
use crate::domain::{Invocation, ProbeInput};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::{Kind, Kw},
    macro_syntax::{MacroExpression, TokenGroup, TokenTree},
    syntax::{Expr, Mode, Name, Pattern, PatternId, StmtKind},
};
use std::{
    collections::BTreeMap,
    sync::{Arc, Mutex},
};

#[derive(Clone, Debug)]
pub(super) struct Input {
    pub name: Option<String>,
    pub span: Span,
}

enum Body<'a> {
    Layout(&'a TokenGroup),
    Binary(crate::domain::Operator),
}

pub(super) struct Site<'a> {
    pub invocation: Span,
    locals: &'a [lang_syntax::syntax::StmtId],
    path: &'a lang_syntax::syntax::Path,
    pub prefix: Option<Span>,
    body: Body<'a>,
    planner: Option<&'a crate::domain::LayoutPlanner>,
    pub inputs: Vec<Input>,
}

fn inline_inputs(group: &TokenGroup, inputs: &mut Vec<Input>) -> Result<(), Diagnostic> {
    for tree in &group.content {
        let TokenTree::Group(child) = tree else {
            continue;
        };
        match child.open.kind {
            Kind::LBrace => {
                if child.content.is_empty() {
                    return Err(Diagnostic::error(
                        Code::E0120,
                        child.span(),
                        "expected a Ril input",
                    ));
                }
                inputs.push(Input {
                    name: None,
                    span: child.contents_span(),
                });
            }
            Kind::LParen | Kind::LBracket => inline_inputs(child, inputs)?,
            _ => {}
        }
    }
    Ok(())
}

/// Parentheses belonging to the caller are part of the expression span,
/// but not part of a nested invocation. In a probe they may even originate
/// from a different macro's binding.
pub(super) fn invocation_span(file: &File, expression: Span) -> Span {
    let mut tokens = file
        .tokens_in(expression)
        .iter()
        .filter(|token| token.kind != Kind::Newline);
    while let (Some(first), Some(last)) = (tokens.next(), tokens.next_back()) {
        if first.kind != Kind::LParen || last.kind != Kind::RParen {
            return first.span.join(last.span);
        }
    }
    expression
}

/// Probes run before the import graph is attached. For an authored source
/// call, use the innermost isolated scope. Once expanding templates, use
/// the actual definition-site namespace, never copied helper declarations.
fn shadows_default(file: &File, name: Span, spelling: &str) -> bool {
    let site = file.origin(name).authored;
    if let Some(shadowed) = file.macro_scopes.contains(site, spelling) {
        return shadowed;
    }
    let ast = &file.original().ast;
    let Some(items) = super::libraries::lexical_items(file, site) else {
        return false;
    };
    items.iter().any(|&id| matches!(&ast.stmt(id).value.kind, StmtKind::Macro(definition) if definition.name.value == spelling))
}

pub(super) fn sites(file: &File) -> Result<Vec<Site<'_>>, Diagnostic> {
    if !file
        .tokens()
        .iter()
        .any(|token| token.kind == Kind::Keyword(Kw::Macro))
    {
        return Ok(Vec::new());
    }
    let mut sites = Vec::new();
    for expression in file.ast.expressions() {
        let Expr::Macro(node) = &expression.value else {
            continue;
        };
        let path = match node.as_ref() {
            MacroExpression::Call(call) => &call.path,
            MacroExpression::FunctionBody { path, .. } => path,
            _ => continue,
        };
        // The closed binary builder also works before static library
        // functions can run. Its two operands stay ordinary Ril expressions.
        if let MacroExpression::Call(call) = node.as_ref()
            && matches!(path.segments.as_slice(), [module, name] if module.name.value == "Macro" && name.name.value == "binary")
        {
            use super::templates::bit_operations::{self, Operation};
            let arguments = call
                .arguments
                .iter()
                .map(|input| input.argument.clone())
                .collect::<Vec<_>>();
            let Some(Operation::Binary(operator, left, right)) =
                bit_operations::parse(&file.ast, path, &arguments, false)?
            else {
                return Err(Diagnostic::error(
                    Code::E0301,
                    path.span,
                    "expected a binary integer builder",
                ));
            };
            if call.body.is_some() || call.arguments.iter().any(|input| input.quote.is_some()) {
                return Err(Diagnostic::error(
                    Code::E0405,
                    path.span,
                    "expected strict binary operands",
                ));
            }
            sites.push(Site {
                locals: call.block.as_deref().unwrap_or_default(),
                path,
                invocation: invocation_span(file, expression.span),
                prefix: None,
                body: Body::Binary(operator),
                planner: None,
                inputs: [left, right]
                    .map(|id| Input {
                        name: None,
                        span: file.ast.expr(id).span,
                    })
                    .into(),
            });
            continue;
        }
        let planner = if file.layout_planners.is_empty() {
            None
        } else {
            let name = path
                .segments
                .iter()
                .map(|segment| segment.name.value.as_str())
                .collect::<Vec<_>>()
                .join("::");
            file.layout_planners.get(&name)
        };
        if planner.is_none()
            && !matches!(path.segments.as_slice(), [segment]
                if super::imports::prelude_macros().contains_key(&segment.name.value)
                    && !shadows_default(file, segment.name.span, &segment.name.value))
        {
            continue;
        }
        if path
            .segments
            .iter()
            .any(|segment| !segment.arguments.is_empty())
        {
            return Err(Diagnostic::error(
                Code::E0340,
                path.span,
                "a layout does not accept generic arguments",
            ));
        }
        let invocation = invocation_span(file, expression.span);
        let mut inputs = Vec::new();
        let (body, prefix) = match node.as_ref() {
            MacroExpression::Call(call) => {
                for argument in &call.arguments {
                    let value = file.ast.expr(argument.argument.value);
                    if argument.quote.is_some() || argument.argument.mode != Mode::Plain {
                        return Err(Diagnostic::error(
                            Code::E0405,
                            value.span,
                            "a layout needs a strict value input",
                        ));
                    }
                    let name = argument
                        .argument
                        .name
                        .as_ref()
                        .map(|name| name.value.clone())
                        .or_else(|| match &value.value {
                            Expr::Path(path) if path.segments.len() == 1 => path
                                .segments
                                .first()
                                .map(|segment| segment.name.value.clone()),
                            _ => None,
                        })
                        .ok_or_else(|| {
                            Diagnostic::error(
                                Code::E0120,
                                value.span,
                                "name this input or use a brace interpolation",
                            )
                        })?;
                    inputs.push(Input {
                        name: Some(name),
                        span: value.span,
                    });
                }
                (
                    call.body.as_ref().ok_or_else(|| {
                        Diagnostic::error(Code::E0120, invocation, "expected a layout body")
                    })?,
                    None,
                )
            }
            MacroExpression::FunctionBody { path, body } => {
                let (statement, function) = file
                    .ast
                    .statements()
                    .find_map(|statement| {
                        let StmtKind::Function(function) = &statement.value.kind else {
                            return None;
                        };
                        (file.ast.expr(function.body?).span == invocation)
                            .then_some((statement, function))
                    })
                    .ok_or_else(|| {
                        Diagnostic::error(Code::E0120, invocation, "unbound domain function")
                    })?;
                let mut prefix = file
                    .tokens_in(Span::new(
                        file.id,
                        statement.span.start,
                        function.name.span.start,
                    ))
                    .iter();
                let start = prefix
                    .find(|token| token.kind == Kind::Keyword(Kw::Macro))
                    .ok_or_else(|| {
                        Diagnostic::error(Code::E0120, invocation, "missing macro prefix")
                    })?;
                let end = prefix
                    .find(|token| token.kind == Kind::RParen)
                    .ok_or_else(|| {
                        Diagnostic::error(Code::E0122, path.span, "unterminated macro prefix")
                    })?;
                for parameter in &function.signature.params {
                    let name = parameter.name.as_ref().ok_or_else(|| {
                        Diagnostic::error(
                            Code::E0120,
                            invocation,
                            "a layout requires named function parameters",
                        )
                    })?;
                    if parameter.mode != Mode::Plain {
                        return Err(Diagnostic::error(
                            Code::E0405,
                            name.span,
                            "a layout requires plain value parameters",
                        ));
                    }
                    inputs.push(Input {
                        name: Some(name.value.clone()),
                        span: name.span,
                    });
                }
                (body, Some(start.span.join(end.span)))
            }
            _ => continue,
        };
        let mut seen = std::collections::BTreeSet::new();
        for input in &inputs {
            if let Some(name) = &input.name
                && !seen.insert(name)
            {
                return Err(Diagnostic::error(
                    Code::E0203,
                    input.span,
                    format!("duplicate layout input '{name}'"),
                ));
            }
        }
        inline_inputs(body, &mut inputs)?;
        sites.push(Site {
            locals: match node.as_ref() {
                MacroExpression::Call(call) => call.block.as_deref().unwrap_or_default(),
                _ => &[],
            },
            path,
            invocation,
            prefix,
            body: Body::Layout(body),
            planner,
            inputs,
        });
    }
    sites.sort_by_key(|site| {
        (
            site.invocation.start,
            std::cmp::Reverse(site.invocation.end),
        )
    });
    Ok(sites)
}

/// The layout planner receives names and widths. A host operand can also
/// read a static local. Evaluate the prefix once, in one lexical scope, and
/// materialize only the values used by operands. Both the width probe and
/// actual lowering must see exactly these same bindings.
fn materialize_locals(
    writer: &mut Writer,
    file: &File,
    site: &Site<'_>,
    generated: Origin,
) -> Result<(), Diagnostic> {
    fn collect<'a>(
        file: &'a File,
        pattern: PatternId,
        names: &mut BTreeMap<&'a str, &'a Name>,
    ) -> Result<(), Diagnostic> {
        let node = file.ast.pattern(pattern);
        match &node.value {
            Pattern::Binding(storage, name) if storage.is_plain() => {
                names.insert(&name.value, name);
            }
            Pattern::Tuple(parts) => {
                for &part in parts {
                    collect(file, part, names)?;
                }
            }
            Pattern::Wildcard => {}
            _ => {
                return Err(Diagnostic::error(
                    Code::E0810,
                    node.span,
                    "expected a plain template binding",
                ));
            }
        }
        Ok(())
    }
    let mut names = BTreeMap::new();
    for &id in site.locals {
        let statement = file.ast.stmt(id);
        let StmtKind::Binding(binding) = &statement.value.kind else {
            return Err(Diagnostic::error(
                Code::E0810,
                statement.span,
                "expected a template binding",
            ));
        };
        if !binding.storage.is_plain() || binding.fallback.is_some() {
            return Err(Diagnostic::error(
                Code::E0810,
                statement.span,
                "expected an immutable template binding",
            ));
        }
        collect(file, binding.pattern, &mut names)?;
    }
    // Inline operands in a DSL are balanced token groups until this pass.
    let used = site
        .inputs
        .iter()
        .flat_map(|input| file.tokens_in(input.span))
        .filter(|token| matches!(token.kind, Kind::Ident(_)))
        .map(|token| token.text(file.source()))
        .collect::<std::collections::BTreeSet<_>>();
    names.retain(|name, _| used.contains(name));
    let tuple = |writer: &mut Writer| {
        if names.len() != 1 {
            writer.punctuation(Kind::LParen, generated);
        }
        for (index, name) in names.values().enumerate() {
            if index != 0 {
                writer.punctuation(Kind::Comma, generated);
            }
            writer.binding(&name.value, file.origin(name.span));
        }
        if names.len() != 1 {
            writer.punctuation(Kind::RParen, generated);
        }
    };
    writer.punctuation(Kind::Keyword(Kw::Let), generated);
    tuple(writer);
    writer.punctuation(Kind::Eq, generated);
    writer.punctuation(Kind::Keyword(Kw::Meta), generated);
    writer.punctuation(Kind::LBrace, generated);
    super::block::write_bindings(writer, file, site.locals, generated);
    tuple(writer);
    writer.punctuation(Kind::RBrace, generated);
    writer.punctuation(Kind::Semi, generated);
    Ok(())
}

pub(super) fn replace(
    file: &File,
    sites: &[Site<'_>],
    mut write: impl FnMut(&mut Writer, &Site<'_>, Origin) -> Result<(), Diagnostic>,
) -> Result<File, Diagnostic> {
    let mut writer = Writer::default();
    let mut tokens = file.tokens().iter().copied().peekable();
    let mut end = 0;
    let mut traces = Vec::new();
    for (index, site) in sites.iter().enumerate() {
        if site.invocation.start < end {
            continue;
        }
        while tokens
            .peek()
            .is_some_and(|token| token.span.start < site.invocation.start)
        {
            if let Some(token) = tokens.next()
                && !site.prefix.is_some_and(|prefix| {
                    token.span.start >= prefix.start && token.span.end <= prefix.end
                })
            {
                writer.copy(file, token);
            }
        }
        while tokens
            .peek()
            .is_some_and(|token| token.kind != Kind::Eof && token.span.start < site.invocation.end)
        {
            tokens.next();
        }
        let authored = file.authored_span(site.invocation);
        let generated = Origin {
            context: index + 1,
            authored,
            invocation: Some(authored),
            probe: false,
            strict: false,
            inferred: false,
        };
        if !site.locals.is_empty() {
            writer.punctuation(Kind::LBrace, generated);
            materialize_locals(&mut writer, file, site, generated)?;
        }
        write(&mut writer, site, generated)?;
        if !site.locals.is_empty() {
            writer.punctuation(Kind::RBrace, generated);
        }
        let inputs = site
            .inputs
            .iter()
            .map(|input| crate::MacroInput {
                name: input.name.clone(),
                span: file.origin(input.span).authored,
                mode: crate::MacroInputMode::Strict,
            })
            .collect();
        traces.push(crate::MacroExpansion::new(
            file,
            site.path,
            site.invocation,
            None,
            inputs,
            generated.context,
        ));
        end = site.invocation.end;
    }
    for token in tokens {
        writer.copy(file, token);
    }
    let mut output = file.clone();
    writer.finish(&mut output)?;
    output.record_expansions(traces);
    Ok(output)
}

fn emit_probe(
    writer: &mut Writer,
    file: &File,
    site: &Site<'_>,
    generated: Origin,
    inputs: &mut Vec<ProbeInput>,
) {
    let invocation = site.identity(file);
    writer.punctuation(Kind::LBrace, generated);
    for (index, input) in site.inputs.iter().enumerate() {
        // Mark only the keyword. All binding and operand identifiers retain
        // their normal hygiene contexts.
        let marker = Origin {
            authored: invocation.reference,
            context: inputs.len(),
            ..generated
        };
        writer.punctuation(Kind::Keyword(Kw::Let), marker);
        writer.binding(&format!("input_{index}"), generated);
        writer.punctuation(Kind::Eq, generated);
        writer.punctuation(Kind::LParen, generated);
        for &token in file.tokens_in(input.span) {
            writer.copy(file, token);
        }
        writer.punctuation(Kind::RParen, generated);
        inputs.push(ProbeInput {
            invocation,
            index,
            expression: file.authored_span(input.span),
        });
        writer.punctuation(Kind::Semi, generated);
    }
    // An unexpanded template has unknown type during partial analysis.
    // Unlike a hole, it does not cut off subsequent control flow.
    writer.push(Kind::Keyword(Kw::Quote), "quote", false, generated);
    writer.punctuation(Kind::LBrace, generated);
    writer.punctuation(Kind::RBrace, generated);
    writer.punctuation(Kind::RBrace, generated);
}

use crate::domain::{Argument, Expression, Plan};
use lang_source::target::CompileTarget;
use lang_syntax::lexer::Prim;

fn number(writer: &mut Writer, text: &str, origin: Origin) -> Result<(), Diagnostic> {
    if text.is_empty() || !text.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(Diagnostic::error(
            Code::E0816,
            origin.authored,
            "invalid generated unsigned integer",
        ));
    }
    writer.push(Kind::Int, text, false, origin);
    Ok(())
}

fn integer_type(
    writer: &mut Writer,
    limit: Option<&str>,
    origin: Origin,
) -> Result<(), Diagnostic> {
    if let Some(limit) = limit {
        number(writer, "0", origin)?;
        writer.push(Kind::DotDot, "..", true, origin);
        number(writer, limit, origin)?;
    } else {
        writer.push(Kind::Primitive(Prim::Int), "int", false, origin);
    }
    Ok(())
}

/// A successful fixed-width plan can recur as a prefix of several probes.
/// Store only the pure plan. Every expansion emits fresh bindings and checks
/// their widths again in the caller. Integer plans can retain literal spans.
pub(crate) type ReadyPlans = Mutex<BTreeMap<Invocation, ReadyPlan>>;

#[derive(Debug)]
pub(crate) struct ReadyPlan {
    target: CompileTarget,
    budget: u64,
    default: crate::domain::Planner,
    planner: Option<crate::domain::LayoutPlanner>,
    inputs: Vec<Argument>,
    body: TokenGroup,
    text: Box<str>,
    plan: Arc<Plan>,
}

impl Site<'_> {
    fn identity(&self, file: &File) -> Invocation {
        let source = file.origin(self.path.span);
        Invocation {
            caller: file.authored_span(self.invocation),
            reference: source.authored,
            context: source.context,
        }
    }

    fn ready_plan(
        &self,
        file: &File,
        body: &TokenGroup,
        inputs: Vec<Argument>,
        fixed: Option<(crate::domain::Planner, CompileTarget)>,
        probing: bool,
    ) -> Result<Arc<Plan>, Diagnostic> {
        let (Some(plans), Some((default, target))) = (&file.layout_plans, fixed) else {
            return self.plan(file, body, inputs, fixed).map(Arc::new);
        };
        let key = self.identity(file);
        let budget = file.expansion_budget;
        let span = body.span();
        let Some(text) = file.source_text().get(span.start..span.end) else {
            return self.plan(file, body, inputs, fixed).map(Arc::new);
        };
        if let Ok(ready) = plans.lock()
            && let Some(entry) = ready.get(&key)
            && entry.target == target
            && entry.budget == budget
            && std::ptr::fn_addr_eq(entry.default, default)
            && match (&entry.planner, self.planner) {
                (Some(previous), Some(current)) => Arc::ptr_eq(&previous.0, &current.0),
                (None, None) => true,
                _ => false,
            }
            && entry.inputs == inputs
            && &entry.body == body
            && &*entry.text == text
        {
            return Ok(Arc::clone(&entry.plan));
        }
        // Never run a planner while the table is locked. Each invocation
        // must have succeeded with its own budget before it can be reused.
        if !probing {
            return self.plan(file, body, inputs, fixed).map(Arc::new);
        }
        let plan = Arc::new(self.plan(file, body, inputs.clone(), fixed)?);
        if plan.results.iter().all(|(_, limit)| limit.is_some())
            && let Ok(mut ready) = plans.lock()
        {
            ready.insert(
                key,
                ReadyPlan {
                    target,
                    budget,
                    default,
                    planner: self.planner.cloned(),
                    inputs,
                    body: body.clone(),
                    text: text.into(),
                    plan: Arc::clone(&plan),
                },
            );
        }
        Ok(plan)
    }

    fn plan(
        &self,
        file: &File,
        body: &TokenGroup,
        inputs: Vec<Argument>,
        default: Option<(crate::domain::Planner, CompileTarget)>,
    ) -> Result<Plan, Diagnostic> {
        if let Some(planner) = self.planner {
            return (planner.0)(file.source(), self.invocation, inputs, &body.content);
        }
        let Some((planner, target)) = default else {
            return Err(Diagnostic::error(
                Code::E0810,
                self.invocation,
                "a layout needs a static planner",
            ));
        };
        planner(
            file.source(),
            self.invocation,
            target,
            file.expansion_budget,
            inputs,
            &body.content,
        )
    }
}

/// Ask the declared Ril planner for a width-independent result before
/// probing host types. A bounded result needs the ordinary contextual
/// check, including a planner that did not use any of its strict slots.
pub(crate) fn plan_independent_inputs(
    file: &mut File,
    target: CompileTarget,
    planner: crate::domain::Planner,
) {
    let mut consumed = std::collections::BTreeSet::new();
    loop {
        let Ok(available) = sites(file) else { return };
        let mut ready = Vec::new();
        let mut plans = std::collections::BTreeMap::new();
        let mut end = 0;
        for site in available {
            let Body::Layout(body) = site.body else {
                continue;
            };
            if site.invocation.start < end
                || site.inputs.is_empty()
                || !consumed.insert(site.identity(file))
            {
                continue;
            }
            let inputs = site
                .inputs
                .iter()
                .map(|input| Argument {
                    name: input.name.clone(),
                    width: None,
                    required_width: None,
                })
                .collect();
            // A missing width or malformed expression is diagnosed only
            // on the final check against the real host environment.
            if let Ok(plan) = site.plan(file, body, inputs, Some((planner, target)))
                && matches!(plan.results.as_slice(), [(_, None)])
            {
                end = site.invocation.end;
                plans.insert(site.invocation, plan);
                ready.push(site);
            }
        }
        if ready.is_empty() {
            return;
        }
        let updated = replace(file, &ready, |writer, site, generated| {
            let Some(plan) = plans.remove(&site.invocation) else {
                return Err(Diagnostic::error(
                    Code::E0811,
                    site.invocation,
                    "repeated input planning",
                ));
            };
            emit(writer, file, site, generated, &plan)
        });
        let Ok(output) = updated else { return };
        *file = output;
    }
}

// A direct expression retains relational and termination proofs on the
// original places. Inline only if each leaf occurs once in source order.
fn ordered(expression: &Expression, next: &mut usize) -> bool {
    match expression {
        Expression::Integer(_) | Expression::IntegerLiteral(_) => true,
        Expression::Input(index) => {
            if *index != *next {
                return false;
            }
            *next += 1;
            true
        }
        Expression::Complement(value) => ordered(value, next),
        Expression::Binary(_, left, right) => ordered(left, next) && ordered(right, next),
    }
}

fn integer(
    writer: &mut Writer,
    file: &File,
    value: &Expression,
    slots: &[Input],
    origin: Origin,
    inline: bool,
) -> Result<(), Diagnostic> {
    match value {
        Expression::Integer(literal) => number(writer, literal, origin)?,
        Expression::IntegerLiteral(span) => {
            let [token] = file.tokens_in(*span) else {
                return Err(Diagnostic::error(
                    Code::E0816,
                    origin.authored,
                    "expected one integer token",
                ));
            };
            if token.span != *span || token.kind != Kind::Int {
                return Err(Diagnostic::error(
                    Code::E0816,
                    origin.authored,
                    "expected an integer token",
                ));
            }
            writer.copy(file, *token);
        }
        Expression::Input(index) => {
            if *index >= slots.len() {
                return Err(Diagnostic::error(
                    Code::E0814,
                    origin.authored,
                    "invalid macro input index",
                ));
            }
            if inline && let Some(slot) = slots.get(*index) {
                writer.punctuation(Kind::LParen, origin);
                for &token in file.tokens_in(slot.span) {
                    writer.copy(file, token);
                }
                writer.punctuation(Kind::RParen, origin);
            } else {
                writer.binding(&format!("input_{index}"), origin);
            }
        }
        Expression::Complement(argument) => {
            writer.punctuation(Kind::LParen, origin);
            writer.push(Kind::BitComplement, "~", false, origin);
            integer(writer, file, argument, slots, origin, inline)?;
            writer.punctuation(Kind::RParen, origin);
        }
        Expression::Binary(operator, left, right) => {
            writer.punctuation(Kind::LParen, origin);
            integer(writer, file, left, slots, origin, inline)?;
            writer.push(
                Kind::BitOperation(*operator),
                operator.spelling(),
                false,
                origin,
            );
            integer(writer, file, right, slots, origin, inline)?;
            writer.punctuation(Kind::RParen, origin);
        }
    }
    Ok(())
}

fn emit(
    writer: &mut Writer,
    file: &File,
    site: &Site<'_>,
    generated: Origin,
    plan: &Plan,
) -> Result<(), Diagnostic> {
    if plan.inputs.len() != site.inputs.len() || plan.results.is_empty() {
        return Err(Diagnostic::error(
            Code::E0314,
            site.invocation,
            "invalid layout arity",
        ));
    }
    let mut next = 0;
    if let [(root, None)] = plan.results.as_slice()
        && !matches!(root, Expression::Input(_))
        && ordered(root, &mut next)
        && next == site.inputs.len()
    {
        if site.prefix.is_some() {
            writer.punctuation(Kind::LBrace, generated);
        }
        integer(writer, file, root, &site.inputs, generated, true)?;
        if site.prefix.is_some() {
            writer.punctuation(Kind::RBrace, generated);
        }
        return Ok(());
    }
    writer.punctuation(Kind::LBrace, generated);
    for (index, (input, limit)) in site.inputs.iter().zip(&plan.inputs).enumerate() {
        writer.punctuation(Kind::Keyword(Kw::Let), generated);
        writer.binding(&format!("input_{index}"), generated);
        writer.punctuation(Kind::Colon, generated);
        integer_type(writer, limit.as_deref(), generated)?;
        writer.punctuation(Kind::Eq, generated);
        writer.punctuation(Kind::LParen, generated);
        for &token in file.tokens_in(input.span) {
            writer.copy(file, token);
        }
        writer.punctuation(Kind::RParen, generated);
        writer.punctuation(Kind::Semi, generated);
    }
    for (index, (value, limit)) in plan.results.iter().enumerate() {
        writer.punctuation(Kind::Keyword(Kw::Let), generated);
        writer.binding(&format!("output_{index}"), generated);
        writer.punctuation(Kind::Colon, generated);
        integer_type(writer, limit.as_deref(), generated)?;
        writer.punctuation(Kind::Eq, generated);
        integer(writer, file, value, &site.inputs, generated, false)?;
        writer.punctuation(Kind::Semi, generated);
    }
    writer.punctuation(Kind::LParen, generated);
    for index in 0..plan.results.len() {
        if index != 0 {
            writer.punctuation(Kind::Comma, generated);
        }
        writer.binding(&format!("output_{index}"), generated);
    }
    writer.punctuation(Kind::RParen, generated);
    writer.punctuation(Kind::RBrace, generated);
    Ok(())
}

pub(crate) fn expand(file: &mut File, target: CompileTarget) -> Result<(), Diagnostic> {
    // Keep the same probe active across every expansion round, including
    // declarations generated by templates and nested function bodies.
    let mut pending = file.layout_probes.take();
    let result = expand_with(
        file,
        file.domain_planner.map(|planner| (planner, target)),
        pending.as_mut(),
    );
    file.layout_probes = pending;
    result
}

/// The embedded graph must load before its own static functions can be called.
/// Closed expression builders rely only on the regular syntax tree.
pub(crate) fn expand_embedded(file: &mut File) -> Result<(), Diagnostic> {
    expand_with(file, None, None)
}

fn expand_with(
    file: &mut File,
    fixed: Option<(crate::domain::Planner, CompileTarget)>,
    mut pending: Option<&mut Vec<ProbeInput>>,
) -> Result<(), Diagnostic> {
    let mut consumed = std::collections::BTreeSet::new();
    loop {
        let sites = sites(file)?;
        if sites.is_empty() {
            return Ok(());
        }
        let result = replace(file, &sites, |writer, site, generated| {
            // Rewriting a domain can expose nested calls in its interpolations.
            // Each round must consume a previously unseen source invocation.
            let invocation = site.identity(file);
            if !consumed.insert(invocation) {
                return Err(Diagnostic::error(
                    Code::E0811,
                    site.invocation,
                    "cyclic bit layout expansion",
                ));
            }
            let body = match site.body {
                Body::Binary(operator) => {
                    if file.expansion_budget < 3 {
                        return Err(Diagnostic::error(
                            Code::E0811,
                            site.invocation,
                            "binary builder exceeds its expansion budget",
                        ));
                    }
                    let root = Expression::Binary(
                        operator,
                        Box::new(Expression::Input(0)),
                        Box::new(Expression::Input(1)),
                    );
                    return integer(writer, file, &root, &site.inputs, generated, true);
                }
                Body::Layout(body) => body,
            };
            let inputs: Vec<_> = site
                .inputs
                .iter()
                .enumerate()
                .map(|(index, input)| {
                    let key = (invocation, index);
                    let width = file.input_widths.get(&key).copied().unwrap_or_default();
                    if width.uninitialized && pending.is_none() {
                        return Err(Diagnostic::error(
                            Code::E0207,
                            input.span,
                            "bit layout depends on a value used before initialization",
                        ));
                    }
                    Ok(Argument {
                        name: input.name.clone(),
                        width: width.width,
                        required_width: width.required_width,
                    })
                })
                .collect::<Result<_, Diagnostic>>()?;
            if let Some(pending) = pending.as_deref_mut()
                && inputs.iter().any(|input| input.required_width.is_none())
            {
                if file.origin(site.path.span).invocation.is_some()
                    && let Ok(plan) = site.plan(file, body, inputs, fixed)
                    && matches!(plan.results.as_slice(), [(_, None)])
                {
                    return emit(writer, file, site, generated, &plan);
                }
                emit_probe(writer, file, site, generated, pending);
                return Ok(());
            }
            let plan = site.ready_plan(file, body, inputs, fixed, pending.is_some())?;
            emit(writer, file, site, generated, &plan)
        })?;
        *file = result;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lang_source::span::{FileId, SourceFile};
    use lang_syntax::{lexer, parser};
    use std::sync::atomic::{AtomicUsize, Ordering};

    fn parse(text: &str) -> Result<File, Diagnostic> {
        let source = SourceFile::from_bytes(FileId(42), "pkg/width.ril".into(), text.as_bytes())?;
        let tokens = lexer::lex(&source)?;
        let syntax = parser::parse(&source, &tokens, parser::FileKind::Module)?;
        Ok(File::new(source, parser::FileKind::Module, syntax, tokens))
    }

    #[test]
    fn block_probes_require_a_possible_layout_call() -> Result<(), Diagnostic> {
        for source in [
            "fn f() -> int { macro { let bits = 1; quote(bits) } }",
            "fn f() -> int { macro { project(42) } }",
            "type sum State { macro { let names = []; names |> Macro::each(variant) } }",
        ] {
            let mut file = parse(source)?;
            file.bind_layout("Packet::fields".into(), |_, _, _, _| unreachable!());
            assert!(!file.may_request_widths(), "{source}");
        }
        for source in [
            "fn f(byte: U8) -> int { macro { let n = 0; bits(byte) { byte } } }",
            "fn f(byte: U8) -> int { macro { Packet::fields { {byte} } } }",
            "quote fn f(value: U8) -> int { macro { bits { {value} } } }",
            "quote fn f() -> int { macro { quote[callee](value) { value } } }",
        ] {
            let mut file = parse(source)?;
            file.bind_layout("Packet::fields".into(), |_, _, _, _| unreachable!());
            assert!(file.may_request_widths(), "{source}");
        }
        Ok(())
    }

    #[test]
    fn fixed_plan_reuse_stays_local_to_the_call_and_its_proofs() -> Result<(), Diagnostic> {
        static CALLS: AtomicUsize = AtomicUsize::new(0);
        fn plan(
            _: &SourceFile,
            span: Span,
            _: CompileTarget,
            budget: u64,
            _: Vec<Argument>,
            _: &[TokenTree],
        ) -> Result<Plan, Diagnostic> {
            CALLS.fetch_add(1, Ordering::Relaxed);
            if budget < 10 {
                return Err(Diagnostic::error(
                    Code::E0811,
                    span,
                    "static budget exhausted",
                ));
            }
            Ok(Plan {
                inputs: vec![Some("256".into())],
                results: vec![(Expression::Input(0), Some("256".into()))],
            })
        }
        fn probe(file: &File, target: CompileTarget) -> Result<(), Diagnostic> {
            let mut temporary = file.clone();
            temporary.begin_layout_probe(plan);
            expand(&mut temporary, target)
        }
        let mut file = parse("fn project(byte: U8) -> U8 { macro(bits(byte) { byte }) }")?;
        let sites = sites(&file)?;
        let site = sites
            .first()
            .ok_or_else(|| Diagnostic::unsupported("missing layout"))?;
        let invocation = site.identity(&file);
        file.set_input_widths(invocation, 0, Some(8), Some(8));
        file.layout_plans = Some(Arc::default());
        probe(&file, CompileTarget::Native)?;
        probe(&file, CompileTarget::Native)?;
        let mut final_file = file.clone();
        final_file.set_domain_planner(plan);
        expand(&mut final_file, CompileTarget::Native)?;
        assert_eq!(CALLS.load(Ordering::Relaxed), 1);
        file.set_input_widths(invocation, 0, Some(8), Some(4));
        probe(&file, CompileTarget::Native)?;
        probe(&file, CompileTarget::C)?;
        assert_eq!(CALLS.load(Ordering::Relaxed), 3);
        file.set_expansion_budget(Some(1));
        for _ in 0..2 {
            assert_eq!(
                probe(&file, CompileTarget::C)
                    .err()
                    .and_then(|error| error.code),
                Some(Code::E0811)
            );
        }
        assert_eq!(CALLS.load(Ordering::Relaxed), 5);
        Ok(())
    }
}
