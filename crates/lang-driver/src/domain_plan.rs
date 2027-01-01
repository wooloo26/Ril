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
        bit_layout::Expression::Input(index, _) => Expression::Input(index),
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

pub(super) fn build(
    source: &SourceFile,
    span: Span,
    target: CompileTarget,
    budget: u64,
    inputs: Vec<Argument>,
    nodes: &[TokenTree],
) -> Result<Plan, Diagnostic> {
    checked(inputs, span, |inputs| {
        bit_layout::plan_for_call(source, span, target, Some(budget), inputs, nodes)
    })
}

pub(super) fn checked(
    inputs: Vec<Argument>,
    span: Span,
    evaluate: impl FnOnce(Vec<Argument>) -> Result<bit_layout::Plan, Diagnostic>,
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
    let layout = evaluate(inputs)?;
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
