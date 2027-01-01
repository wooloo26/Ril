//! Translate the static layout into a restricted builder. In particular, a
//! planner cannot manufacture an arbitrary Ril token, statement, or proof.
use crate::bit_layout;
use lang_hir::domain::{Argument, Expression, Operator, Plan};
use lang_source::{
    diag::{Code, Diagnostic},
    span::{SourceFile, Span},
    target::CompileTarget,
};
use lang_syntax::macro_syntax::TokenTree;
use lang_ty::tir::TirBinaryOp;
use num_bigint::BigInt;

fn translate(value: bit_layout::Expression, span: Span) -> Result<Expression, Diagnostic> {
    Ok(match value {
        bit_layout::Expression::Constant(number) => Expression::Integer(number.to_string()),
        bit_layout::Expression::Input(index, _) | bit_layout::Expression::IntegerInput(index) => {
            Expression::Input(index)
        }
        bit_layout::Expression::Complement(value) => {
            Expression::Complement(Box::new(translate(*value, span)?))
        }
        bit_layout::Expression::Binary(operator, left, right) => {
            let checked = match operator {
                TirBinaryOp::BitAnd => Operator::And,
                TirBinaryOp::BitOr => Operator::Or,
                TirBinaryOp::BitXor => Operator::Xor,
                TirBinaryOp::Shl => Operator::ShiftLeft,
                TirBinaryOp::Shr => Operator::ShiftRight,
                _ => {
                    return Err(Diagnostic::error(
                        Code::E0816,
                        span,
                        "unsupported integer operation",
                    ));
                }
            };
            Expression::Binary(
                checked,
                Box::new(translate(*left, span)?),
                Box::new(translate(*right, span)?),
            )
        }
    })
}

pub fn build(
    source: &SourceFile,
    span: Span,
    target: CompileTarget,
    budget: u64,
    inputs: Vec<Argument>,
    nodes: &[TokenTree],
) -> Result<Plan, Diagnostic> {
    checked(source, nodes, inputs, span, |inputs| {
        bit_layout::plan_for_call(source, span, target, Some(budget), inputs, nodes)
    })
}

pub(super) fn checked(
    source: &SourceFile,
    nodes: &[TokenTree],
    inputs: Vec<Argument>,
    span: Span,
    evaluate: impl FnOnce(Vec<Argument>) -> Result<bit_layout::Computation, Diagnostic>,
) -> Result<Plan, Diagnostic> {
    // These widths are merely inferred. Re-establish every range in the
    // caller, even when an optimization discarded all uses of the input.
    let constraints = inputs
        .iter()
        .map(|input| {
            input
                .required_width
                .map(|width| (BigInt::from(1) << width).to_string())
        })
        .collect();
    let count = inputs.len();
    let layout = match evaluate(inputs)? {
        bit_layout::Computation::Integer(root) => {
            let mut expression = translate(root, span)?;
            preserve_literals(source, nodes, &mut expression);
            return Ok(Plan {
                inputs: vec![None; count],
                results: vec![(expression, None)],
            });
        }
        bit_layout::Computation::Fixed(layout) => layout,
        bit_layout::Computation::Invalid(error) => {
            return Err(error.diagnostic(source, nodes, span));
        }
    };
    let results = layout
        .roots
        .into_iter()
        .zip(layout.limits)
        .map(|(root, limit)| Ok((translate(root, span)?, Some(limit.to_string()))))
        .collect::<Result<_, Diagnostic>>()?;
    Ok(Plan {
        inputs: constraints,
        results,
    })
}

// A checked tree can retain the original radix and diagnostic ranges for
// literals copied in order. A changed or synthetic constant stays generated.
fn preserve_literals(source: &SourceFile, nodes: &[TokenTree], expression: &mut Expression) {
    use lang_syntax::lexer::Kind;
    let mut pending: Vec<_> = nodes.iter().rev().collect();
    let mut expressions = vec![expression];
    while let Some(part) = expressions.pop() {
        match part {
            Expression::Binary(_, left, right) => {
                expressions.push(right);
                expressions.push(left);
            }
            Expression::Complement(value) => expressions.push(value),
            Expression::Integer(number) => {
                while let Some(node) = pending.pop() {
                    match node {
                        TokenTree::Token(token) if token.kind == Kind::Int => {
                            if bit_layout::number(source, *token)
                                .is_ok_and(|n| n.to_string() == *number)
                            {
                                *part = Expression::IntegerLiteral(token.span);
                            }
                            break;
                        }
                        TokenTree::Group(group) if group.open.kind == Kind::LParen => {
                            pending.extend(group.content.iter().rev());
                        }
                        _ => {}
                    }
                }
            }
            Expression::Input(_) | Expression::IntegerLiteral(_) => {}
        }
    }
}
