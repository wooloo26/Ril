use super::{File, Origin, Writer};
use crate::domain::ProbeInput;
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::{Kind, Kw},
    macro_syntax::{MacroExpression, TokenGroup, TokenTree},
    syntax::{Expr, Mode, StmtKind},
};

#[derive(Clone, Debug)]
pub(super) struct Input {
    pub name: Option<String>,
    pub span: Span,
}

pub(super) struct Site<'a> {
    pub invocation: Span,
    path: &'a lang_syntax::syntax::Path,
    pub prefix: Option<Span>,
    pub body: &'a TokenGroup,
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
fn shadows_default(file: &File, name: Span) -> bool {
    let site = file.origin(name).authored;
    if let Some(shadowed) = file.macro_scopes.contains(site, "bits") {
        return shadowed;
    }
    let ast = &file.original().ast;
    let mut items = ast.items.as_slice();
    while let Some(children) = items.iter().find_map(|&id| {
        let stmt = ast.stmt(id);
        if let StmtKind::Sub { items, .. } = &stmt.value.kind
            && stmt.span.start <= site.start
            && site.end <= stmt.span.end
        {
            Some(items.as_slice())
        } else {
            None
        }
    }) {
        items = children;
    }
    items.iter().any(|&id| matches!(&ast.stmt(id).value.kind, StmtKind::Macro(definition) if definition.name.value == "bits"))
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
                if segment.name.value == "bits" && !shadows_default(file, segment.name.span))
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
            path,
            invocation,
            prefix,
            body,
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
        };
        write(&mut writer, site, generated)?;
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

pub(crate) fn probe(
    file: &File,
    target: CompileTarget,
    planner: crate::domain::Planner,
) -> Result<Option<(File, Vec<ProbeInput>)>, Diagnostic> {
    let mut output = file.clone();
    let mut inputs = Vec::new();
    expand_with(&mut output, Some((planner, target)), Some(&mut inputs))?;
    Ok((!inputs.is_empty()).then_some((output, inputs)))
}

fn emit_probe(
    writer: &mut Writer,
    file: &File,
    site: &Site<'_>,
    generated: Origin,
    inputs: &mut Vec<ProbeInput>,
) {
    writer.punctuation(Kind::LBrace, generated);
    for (index, input) in site.inputs.iter().enumerate() {
        writer.punctuation(Kind::Keyword(Kw::Let), generated);
        writer.binding(&format!("input_{index}"), generated);
        writer.punctuation(Kind::Eq, generated);
        writer.punctuation(Kind::LParen, generated);
        for &token in file.tokens_in(input.span) {
            writer.copy(file, token);
        }
        writer.punctuation(Kind::RParen, generated);
        inputs.push(ProbeInput {
            invocation: generated.authored,
            index,
            expression: file.authored_span(input.span),
        });
        writer.punctuation(Kind::Semi, generated);
    }
    // An unexpanded template has unknown type during partial analysis.
    // Unlike a hole, it does not cut off subsequent control flow.
    writer.push(Kind::Keyword(Kw::Macro), "macro", false, generated);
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

impl Site<'_> {
    fn integer_mode(&self, file: &File) -> bool {
        if self.planner.is_some() {
            return false;
        }
        let first = self
            .body
            .content
            .iter()
            .find(|item| !matches!(item,TokenTree::Token(token) if token.kind==Kind::Newline));
        matches!(first, Some(TokenTree::Token(token)) if token.text(file.source())=="integer")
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
    plan: Plan,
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
    let result = expand_with(
        file,
        file.domain_planner.map(|planner| (planner, target)),
        None,
    );
    // Release the preliminary typed environment before storing the final HIR.
    if !file.layout_planners.is_empty() {
        file.layout_planners = Default::default();
        if let Some(original) = &mut file.original {
            std::sync::Arc::make_mut(original).layout_planners = Default::default();
        }
    }
    result
}

/// The embedded graph must load before its own static functions can be called.
/// Integer mode only needs lexical slots, so it has no dependency on that graph.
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
        // Probe only files containing dependent fixed-width operands. A
        // lexical integer-only file and a file of constant layouts need no
        // speculative program unless another layout consumes their results.
        if pending.is_some()
            && consumed.is_empty()
            && sites
                .iter()
                .all(|site| site.inputs.is_empty() || site.integer_mode(file))
            && sites.iter().all(|site| {
                site.inputs.iter().all(|input| {
                    !file
                        .tokens_in(input.span)
                        .iter()
                        .any(|token| token.kind == Kind::Keyword(Kw::Macro))
                })
            })
        {
            return Ok(());
        }
        let result = replace(file, &sites, |writer, site, generated| {
            // Rewriting a domain can expose nested calls in its interpolations.
            // Each round must consume a previously unseen source invocation.
            if !consumed.insert(generated.authored) {
                return Err(Diagnostic::error(
                    Code::E0811,
                    site.invocation,
                    "cyclic bit layout expansion",
                ));
            }
            let inputs: Vec<_> = site
                .inputs
                .iter()
                .enumerate()
                .map(|(index, input)| {
                    let key = (file.authored_span(site.invocation), index);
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
                && !site.integer_mode(file)
                && inputs.iter().any(|input| input.required_width.is_none())
            {
                emit_probe(writer, file, site, generated, pending);
                return Ok(());
            }
            let plan = if let Some(planner) = site.planner {
                (planner.0)(file.source(), site.invocation, inputs, &site.body.content)?
            } else if site.integer_mode(file) {
                if file.tokens_in(site.body.span()).len() as u64 > file.expansion_budget {
                    return Err(Diagnostic::error(
                        Code::E0811,
                        site.invocation,
                        "integer layout exceeds its expansion budget",
                    ));
                }
                let expression = crate::domain::integer_plan(
                    file.source(),
                    site.invocation,
                    &inputs,
                    &site.body.content,
                )?;
                Plan {
                    inputs: vec![None; inputs.len()],
                    results: vec![(expression, None)],
                }
            } else {
                let Some((planner, target)) = fixed else {
                    return Err(Diagnostic::error(
                        Code::E0810,
                        site.invocation,
                        "fixed-width bit layouts need a static planner",
                    ));
                };
                planner(
                    file.source(),
                    site.invocation,
                    target,
                    file.expansion_budget,
                    inputs,
                    &site.body.content,
                )?
            };
            emit(writer, file, site, generated, plan)
        })?;
        *file = result;
    }
}
