//! Lossless boundaries shared by macro calls, templates and syntax patterns.
//!
//! No field is assigned a DSL meaning here. In particular a brace group may
//! be a JSON object, an input, or literal text. Classification is up to the
//! macro that accepts it. Spans retain comments and whitespace between tokens.
use crate::{
    lexer::{Kind, Token},
    syntax::{Argument, ExprId, GenericParam, Name, Path, TypeId},
};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MacroPosition {
    MatchArms,
    Variants,
    ForeignFunctions,
    Statements,
    Declarations,
    RecordFields,
    RecordValues,
    TupleTypes,
    TupleValues,
    Type,
    Pattern,
}
impl MacroPosition {
    pub const ALL: &[Self] = &[
        Self::MatchArms,
        Self::Variants,
        Self::ForeignFunctions,
        Self::Statements,
        Self::Declarations,
        Self::RecordFields,
        Self::RecordValues,
        Self::TupleTypes,
        Self::TupleValues,
        Self::Type,
        Self::Pattern,
    ];

    pub const fn type_name(self) -> &'static str {
        match self {
            Self::MatchArms => "Arms",
            Self::Variants => "Variants",
            Self::ForeignFunctions => "ForeignFunctions",
            Self::Statements => "Statements",
            Self::Declarations => "Declarations",
            Self::RecordFields => "RecordFields",
            Self::RecordValues => "RecordValues",
            Self::TupleTypes => "TupleTypes",
            Self::TupleValues => "TupleValues",
            Self::Type => "Type",
            Self::Pattern => "Pattern",
        }
    }

    pub fn from_type_name(name: &str) -> Option<Self> {
        match name {
            "Arms" => Some(Self::MatchArms),
            "Variants" => Some(Self::Variants),
            "ForeignFunctions" => Some(Self::ForeignFunctions),
            "Statements" => Some(Self::Statements),
            "Declarations" => Some(Self::Declarations),
            "RecordFields" => Some(Self::RecordFields),
            "RecordValues" => Some(Self::RecordValues),
            "TupleTypes" => Some(Self::TupleTypes),
            "TupleValues" => Some(Self::TupleValues),
            "Type" => Some(Self::Type),
            "Pattern" => Some(Self::Pattern),
            _ => None,
        }
    }

    pub fn comma_separated(self) -> bool {
        matches!(
            self,
            Self::RecordFields | Self::RecordValues | Self::TupleTypes | Self::TupleValues
        )
    }
}

/// A structural type describes the insertion position and its contract.
/// An actual fragment and its lexical bindings stay with the expander.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FragmentKind {
    Expression,
    /// The unnamed result of projecting a quoted expression's read-only view.
    View,
    Position(MacroPosition),
}

impl FragmentKind {
    pub const fn arity(self) -> usize {
        match self {
            Self::Expression => 1,
            Self::Position(MacroPosition::MatchArms) => 2,
            Self::Position(_) | Self::View => 0,
        }
    }
}

/// This order is shared by the static predicate bridge and the HIR shape solver.
pub const TEMPLATE_SHAPES: [(&str, usize, bool); 12] = [
    ("Expression", 1, false),
    ("Statements", 0, true),
    ("MatchArms", 0, true),
    ("Variants", 0, true),
    ("ForeignFunctions", 0, true),
    ("Declarations", 0, true),
    ("RecordFields", 0, true),
    ("RecordValues", 0, true),
    ("TupleTypes", 0, true),
    ("TupleValues", 0, true),
    ("Type", 1, false),
    ("Pattern", 1, false),
];

pub type TemplateConstraint = [bool; TEMPLATE_SHAPES.len()];

/// A call in a list awaiting expansion. The opening delimiter identifies
/// the owner. The index counts preceding ordinary members, so adjacent
/// insertions may have the same index and retain their source order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MacroInsertion {
    pub expression: ExprId,
    pub position: MacroPosition,
    pub opening: Span,
    pub index: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TokenTree {
    Token(Token),
    Group(TokenGroup),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TokenGroup {
    pub open: Token,
    pub content: Vec<TokenTree>,
    pub close: Token,
}

impl TokenTree {
    pub fn span(&self) -> Span {
        match self {
            Self::Token(token) => token.span,
            Self::Group(group) => group.span(),
        }
    }

    pub fn flatten_into(&self, tokens: &mut Vec<Token>) {
        match self {
            Self::Token(token) => tokens.push(*token),
            Self::Group(group) => {
                tokens.push(group.open);
                for child in &group.content {
                    child.flatten_into(tokens);
                }
                tokens.push(group.close);
            }
        }
    }
}

fn closing(kind: Kind) -> Option<(Kind, &'static str)> {
    Some(match kind {
        Kind::LParen => (Kind::RParen, ")"),
        Kind::LBracket => (Kind::RBracket, "]"),
        Kind::LBrace | Kind::DotLBrace => (Kind::RBrace, "}"),
        Kind::StringStart => (Kind::StringEnd, "\""),
        Kind::InterpolationStart => (Kind::InterpolationEnd, "}"),
        _ => return None,
    })
}

impl TokenGroup {
    pub fn span(&self) -> Span {
        self.open.span.join(self.close.span)
    }

    pub fn contents_span(&self) -> Span {
        Span::new(
            self.open.span.file,
            self.open.span.end,
            self.close.span.start,
        )
    }

    /// Openers and closers are recognized by token kind, never by the text
    /// inside a string. No angle-bracket speculation in a domain language.
    pub(crate) fn parse(
        tokens: &[Token],
        start: usize,
        remaining_depth: usize,
        mut recovery: Option<&mut Vec<Diagnostic>>,
    ) -> Result<(Self, usize), Diagnostic> {
        let Some(open) = tokens.get(start).copied() else {
            return Err(Diagnostic::error(
                Code::E0121,
                Span::default(),
                "expected a macro delimiter",
            ));
        };
        let Some((end, spelling)) = closing(open.kind) else {
            return Err(Diagnostic::error(
                Code::E0120,
                open.span,
                "expected a macro delimiter",
            ));
        };
        if remaining_depth == 0 {
            return Err(Diagnostic::error(
                Code::E0120,
                open.span,
                "source nesting exceeds the parser limit",
            ));
        }
        let mut content = Vec::new();
        let mut position = start + 1;
        while let Some(&token) = tokens.get(position) {
            match token.kind {
                kind if kind == end => {
                    return Ok((
                        Self {
                            open,
                            content,
                            close: token,
                        },
                        position + 1,
                    ));
                }
                kind if closing(kind).is_some() => {
                    let (group, next) = Self::parse(
                        tokens,
                        position,
                        remaining_depth - 1,
                        recovery.as_deref_mut(),
                    )?;
                    content.push(TokenTree::Group(group));
                    position = next;
                }
                Kind::Eof => break,
                Kind::RParen
                | Kind::RBracket
                | Kind::RBrace
                | Kind::StringEnd
                | Kind::InterpolationEnd => {
                    let error = Diagnostic::error(
                        Code::E0123,
                        token.span,
                        format!("mismatched macro delimiter, expected '{spelling}'"),
                    );
                    let Some(reports) = recovery else {
                        return Err(error);
                    };
                    // Keep the malformed pair together for source tools without
                    // swallowing a following, independently valid declaration.
                    reports.push(error);
                    return Ok((
                        Self {
                            open,
                            content,
                            close: token,
                        },
                        position + 1,
                    ));
                }
                _ => {
                    content.push(TokenTree::Token(token));
                    position += 1;
                }
            }
        }
        Err(Diagnostic::error(
            Code::E0122,
            open.span,
            format!("unclosed macro delimiter, expected '{spelling}'"),
        ))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InputKind {
    Value,
    Static,
    Quote,
}

#[derive(Clone, Debug)]
pub struct InputType {
    pub kind: InputKind,
    pub ty: TypeId,
}

#[derive(Clone, Debug)]
pub enum MacroParameterType {
    Input(InputType),
    Generator {
        /// Original callable including access, effects and quotation boundaries.
        signature: TypeId,
        inputs: Vec<InputType>,
        result: TypeId,
    },
}

#[derive(Clone, Debug)]
pub struct MacroParameter {
    pub name: Name,
    pub ty: MacroParameterType,
}

#[derive(Clone, Debug)]
pub struct MacroDefinition {
    /// A quote function supplies its template directly. A static function
    /// producing structure computes its result in the static environment.
    pub is_template: bool,
    pub name: Name,
    pub generics: Vec<GenericParam>,
    pub parameters: Vec<MacroParameter>,
    pub result: TypeId,
    pub body: TokenGroup,
}

#[derive(Clone, Debug)]
pub struct MacroArgument {
    pub quote: Option<Span>,
    pub argument: Argument,
}

#[derive(Clone, Debug)]
pub struct MacroCall {
    /// A braced invocation owns a lexical prefix, even when it is empty.
    pub block: Option<Vec<crate::syntax::StmtId>>,
    pub path: Path,
    pub arguments: Vec<MacroArgument>,
    pub body: Option<TokenGroup>,
}

#[derive(Clone, Debug)]
pub enum MacroExpression {
    Call(MacroCall),
    /// A block whose tail computes a fragment directly.
    Block(ExprId),
    FunctionBody {
        path: Path,
        body: TokenGroup,
    },
    Template(TokenGroup),
    Splice(TokenGroup),
}

impl MacroExpression {
    /// Source statements preceding the unique expansion result.
    pub fn block_prefix<'a>(
        &'a self,
        tree: &'a crate::syntax::Ast,
    ) -> Option<&'a [crate::syntax::StmtId]> {
        match self {
            Self::Call(call) => call.block.as_deref(),
            Self::Block(id) => match &tree.expr(*id).value {
                crate::syntax::Expr::Block { statements, .. } => {
                    statements.split_last().map(|(_, before)| before)
                }
                _ => None,
            },
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::MacroPosition;

    #[test]
    fn macro_position_all_roundtrips_type_names() {
        for &position in MacroPosition::ALL {
            assert_eq!(
                MacroPosition::from_type_name(position.type_name()),
                Some(position)
            );
        }
    }
}
