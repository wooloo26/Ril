//! A layout signature and its implementation must apply the same resolved
//! static function to the one view supplied by the caller. Parse the template
//! body as Ril. No user input becomes freshly parsed source text.
use std::{collections::BTreeMap, path::Path};

use crate::{DefinitionId, File, Program, ScopeId, expansion::imports};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::{Kind, Token},
    macro_syntax::{InputKind, MacroDefinition, MacroParameterType},
    parser::{self, FileKind},
    syntax::{Ast, Expr, ExprId, Member, Mode, Name, Path as SyntaxPath, StmtKind, Type},
};

#[derive(Clone, Copy, Debug)]
pub struct LayoutDeclaration {
    pub planner: DefinitionId,
    pub caller: Span,
    pub output: DefinitionId,
    pub limits_projection: bool,
}

fn builder(path: &SyntaxPath, name: &str) -> bool {
    matches!(path.segments.as_slice(), [module, member]
        if module.name.value == "Macro" && member.name.value == name
            && module.arguments.is_empty() && member.arguments.is_empty())
}

fn parameter<'a>(file: &File, definition: &'a MacroDefinition) -> Option<&'a Name> {
    let ast = &file.ast;
    let [site] = definition.parameters.as_slice() else {
        return None;
    };
    let MacroParameterType::Input(input) = &site.ty else {
        return None;
    };
    let Type::Named(path) = &ast.ty(input.ty).value else {
        return None;
    };
    if input.kind != InputKind::Value || !builder(path, "Call") {
        return None;
    }
    // An open call becomes a layout only when its implementation requests
    // the layout builder. Other uses have an ordinary macro result.
    let tree = layout_body(file, definition)?;
    let statements = &tree.items;
    let expression = single_expression(&tree, statements)?;
    let (constructor, _) = call(&tree, expression)?;
    builder(constructor, "layout").then_some(&site.name)
}

/// Only a whole, explicit insertion requests layout planning.
fn layout_body(file: &File, definition: &MacroDefinition) -> Option<Ast> {
    use lang_syntax::{lexer::Kw, macro_syntax::TokenTree};
    let mut items = definition
        .body
        .content
        .iter()
        .filter(|t| !matches!(t,TokenTree::Token(token) if token.kind==Kind::Newline));
    let (Some(TokenTree::Token(marker)), Some(TokenTree::Group(body)), None) =
        (items.next(), items.next(), items.next())
    else {
        return None;
    };
    if !definition.is_template
        || marker.kind != Kind::Keyword(Kw::Quote)
        || body.open.kind != Kind::LBracket
    {
        return None;
    }
    let contents = body.contents_span();
    let mut tokens = file.tokens_in(contents).to_vec();
    tokens.push(Token {
        kind: Kind::Eof,
        span: file.source().span(contents.end, contents.end),
        tight_left: false,
    });
    parser::parse(file.source(), &tokens, FileKind::Snippet).ok()
}

fn call(ast: &Ast, expression: ExprId) -> Option<(&SyntaxPath, ExprId)> {
    let Expr::Call { callee, args } = &ast.expr(expression).value else {
        return None;
    };
    let Expr::Path(function) = &ast.expr(*callee).value else {
        return None;
    };
    let [argument] = args.as_slice() else {
        return None;
    };
    (argument.mode == Mode::Plain && argument.name.is_none()).then_some((function, argument.value))
}

fn single_expression(ast: &Ast, statements: &[lang_syntax::syntax::StmtId]) -> Option<ExprId> {
    let [statement] = statements else { return None };
    let StmtKind::Expr(expression) = ast.stmt(*statement).value.kind else {
        return None;
    };
    Some(expression)
}

fn field(ast: &Ast, expression: ExprId, name: &str) -> Option<ExprId> {
    let Expr::Member {
        base,
        member: Member::Name(member),
        safe: false,
    } = &ast.expr(expression).value
    else {
        return None;
    };
    (member.value == name).then_some(*base)
}

fn planner<'a>(ast: &'a Ast, expression: ExprId, site: &Name) -> Option<&'a SyntaxPath> {
    let (function, argument) = call(ast, expression)?;
    let receiver = field(ast, argument, "view")?;
    let Expr::Path(path) = &ast.expr(receiver).value else {
        return None;
    };
    let [binding] = path.segments.as_slice() else {
        return None;
    };
    (binding.name.value == site.value && binding.arguments.is_empty()).then_some(function)
}

/// Classify resolved declarations, including aliases. A prelude template
/// with a different contract must still use ordinary template expansion.
fn layout_providers() -> &'static BTreeMap<Span, &'static str> {
    static PROVIDERS: std::sync::OnceLock<BTreeMap<Span, &'static str>> =
        std::sync::OnceLock::new();
    PROVIDERS.get_or_init(|| {
        let mut providers = BTreeMap::new();
        for module in crate::builtins::stdlib_modules() {
            let file = &module.file;
            for &id in &file.ast.items {
                if let StmtKind::Macro(definition) = &file.ast.stmt(id).value.kind
                    && parameter(file, definition).is_some()
                {
                    providers.insert(definition.name.span, module.import_key);
                }
            }
        }
        providers
    })
}

pub(crate) fn is_prelude_layout(name: &str) -> bool {
    imports::prelude_macros()
        .get(name)
        .is_some_and(|span| layout_providers().contains_key(span))
}

pub fn prelude_layout_module() -> Result<&'static str, Diagnostic> {
    let prelude = imports::prelude_macros();
    let mut providers = layout_providers()
        .iter()
        .filter(|(site, _)| prelude.values().any(|span| span == *site));
    let Some((_, &module)) = providers.next() else {
        return Err(Diagnostic::error(
            Code::E0202,
            Span::default(),
            "missing standard layout declaration",
        ));
    };
    if let Some((&site, _)) = providers.next() {
        return Err(Diagnostic::error(
            Code::E0203,
            site,
            "multiple default layout declarations in the prelude",
        ));
    }
    Ok(module)
}

impl File {
    fn imports_prelude_name(&self) -> bool {
        use lang_syntax::syntax::ImportTarget;
        self.ast.statements().any(|node| {
            let StmtKind::Import(import) = &node.value.kind else {
                return false;
            };
            match &import.target {
                ImportTarget::Items(items) => items.iter().any(|(name, alias)| {
                    imports::prelude_macros().contains_key(&alias.as_ref().unwrap_or(name).value)
                }),
                ImportTarget::Glob => true,
                ImportTarget::Module(_) => false,
            }
        })
    }

    pub fn declares_layouts(&self) -> bool {
        self.imports_prelude_name()
            || self
                .ast
                .statements()
                .any(|statement| match &statement.value.kind {
                    StmtKind::Macro(definition) => parameter(self, definition).is_some(),
                    StmtKind::Import(import) => {
                        let Some(parts) = import.file.as_deref() else {
                            return false;
                        };
                        if parts.len() < 2 || parts.first().is_none_or(|root| root.value != "std") {
                            return false;
                        }
                        let import_key = parts
                            .iter()
                            .map(|part| part.value.as_str())
                            .collect::<Vec<_>>()
                            .join("/");
                        layout_providers().values().any(|&path| path == import_key)
                    }
                    _ => false,
                })
    }
}

impl Program {
    fn layout_scope(&self, file: &File, declaration: Span) -> Option<ScopeId> {
        let mut scope = self.module_scope(file.id);
        let mut items = file.ast.items.as_slice();
        while let Some((name, nested)) = items.iter().find_map(|&item| {
            let node = file.ast.stmt(item);
            match &node.value.kind {
                StmtKind::Sub { name, items, .. }
                    if node.span.start <= declaration.start && node.span.end >= declaration.end =>
                {
                    Some((name, items))
                }
                _ => None,
            }
        }) {
            scope = self.namespace(self.lookup(scope, scope, name, Code::E0204).ok()?)?;
            items = nested;
        }
        Some(scope)
    }

    fn layout_declaration(
        &self,
        file: &File,
        definition: &MacroDefinition,
        site: &Name,
    ) -> Result<LayoutDeclaration, Diagnostic> {
        let invalid = || {
            Diagnostic::error(
                Code::E0301,
                definition.name.span,
                "expected one layout planner applied to the call view in both the output type and the template",
            )
        };
        if !definition.generics.is_empty() {
            return Err(invalid());
        }
        let scope = self
            .layout_scope(file, definition.name.span)
            .ok_or_else(invalid)?;
        let Type::Named(output) = &file.ast.ty(definition.result).value else {
            return Err(invalid());
        };
        let mut output = output.clone();
        let last = output.segments.last_mut().ok_or_else(invalid)?;
        let [argument] = last.arguments.as_slice() else {
            return Err(invalid());
        };
        let block = argument.as_value_expr().ok_or_else(invalid)?;
        last.arguments.clear();
        let output = self
            .resolve_static_path(scope, &output)
            .ok_or_else(invalid)?;
        let Expr::Block {
            statements,
            helpers,
        } = &file.ast.expr(block).value
        else {
            return Err(invalid());
        };
        if !helpers.is_empty() {
            return Err(invalid());
        }
        let limits = single_expression(&file.ast, statements).ok_or_else(invalid)?;
        let projected = field(&file.ast, limits, "limits");
        let result_plan = projected.unwrap_or(limits);
        let path = planner(&file.ast, result_plan, site).ok_or_else(invalid)?;
        let selected = self.resolve_static_path(scope, path).ok_or_else(invalid)?;

        let tree = layout_body(file, definition).ok_or_else(invalid)?;
        let expression = single_expression(&tree, &tree.items).ok_or_else(invalid)?;
        let (constructor, body_plan) = call(&tree, expression).ok_or_else(invalid)?;
        let implementation = planner(&tree, body_plan, site).ok_or_else(invalid)?;
        if !builder(constructor, "layout")
            || self.resolve_static_path(scope, implementation) != Some(selected)
        {
            return Err(invalid());
        }
        Ok(LayoutDeclaration {
            planner: selected,
            caller: definition.name.span,
            output,
            limits_projection: projected.is_some(),
        })
    }

    pub fn layout_declarations(
        &self,
        caller: &mut File,
    ) -> Result<BTreeMap<String, Result<LayoutDeclaration, Diagnostic>>, Diagnostic> {
        if caller.imports_prelude_name() {
            let (scopes, _) = imports::MacroScopes::collect(self, caller)?;
            caller.macro_scopes = std::sync::Arc::new(scopes);
        }
        let mut result = BTreeMap::new();
        for (path, owner, item) in imports::macro_bindings(self, caller)? {
            let Some(file) = imports::definition_file(self, owner) else {
                continue;
            };
            let StmtKind::Macro(definition) = &file.ast.stmt(item).value.kind else {
                continue;
            };
            if let Some(site) = parameter(file, definition) {
                result.insert(path, self.layout_declaration(file, definition, site));
            }
        }
        Ok(result)
    }

    /// The default layout is itself a library declaration. The compiler
    /// selects its public entry, not a hard-coded meta-function name.
    pub fn standard_layout(&self) -> Result<LayoutDeclaration, Diagnostic> {
        let provider = prelude_layout_module()?;
        for (module, scope) in self.module_scopes() {
            if module != Path::new(provider) {
                continue;
            }
            let file = self.file(self.scope_file(scope)).original();
            for &item in &file.ast.items {
                if let StmtKind::Macro(definition) = &file.ast.stmt(item).value.kind
                    && imports::prelude_macros()
                        .values()
                        .any(|location| *location == definition.name.span)
                    && let Some(site) = parameter(file, definition)
                {
                    return self.layout_declaration(file, definition, site);
                }
            }
        }
        Err(Diagnostic::error(
            Code::E0202,
            Span::default(),
            "missing standard layout declaration",
        ))
    }
}
