//! Domain patterns are ordinary Ril match arms. Match the balanced trees
//! before committing any input bindings. A rejected guard has no effects.
use super::super::{blocks::Block, body::Captures};
use super::{Environment, Evaluator, Result, Value, error};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    macro_syntax::MacroExpression,
    syntax::{Ast, Expr, MatchArm, Pattern},
};
use std::sync::Arc;

impl Evaluator<'_> {
    pub(super) fn bind_inline(&mut self, mut block: Block) -> Value {
        let index = self.inline.len();
        block.rename(index);
        self.inline.push(block);
        Value::Inline(index)
    }

    pub(super) fn select(
        &mut self,
        tree: &Arc<Ast>,
        subject: Value,
        arms: &[MatchArm],
        environment: &Environment,
        context: usize,
        span: Span,
    ) -> Result<Value> {
        let Value::Body(group) = subject else {
            return Err(error(span, "expected a structured macro input"));
        };
        for arm in arms {
            let Some((pattern, guard, result)) = arm.as_case() else {
                return Err(error(span, "expected a domain pattern"));
            };
            let mut local = environment.clone();
            let mut captures = match &tree.pattern(pattern).value {
                Pattern::Wildcard => Captures::default(),
                Pattern::Macro(expression) => {
                    let Expr::Macro(pattern) = &tree.expr(*expression).value else {
                        return Err(error(span, "expected a template pattern"));
                    };
                    let MacroExpression::Template(pattern) = pattern.as_ref() else {
                        return Err(error(span, "expected a template pattern"));
                    };
                    self.spend(pattern.span(), pattern.content.len() + group.content.len())?;
                    let Some(captures) = Captures::select(self.file, pattern, &group.content)?
                    else {
                        continue;
                    };
                    captures
                }
                _ => {
                    return Err(error(
                        tree.pattern(pattern).span,
                        "expected a structured template or wildcard",
                    ));
                }
            };
            let inputs = self.domain_inputs.len();
            let blocks = self.inline.len();
            for slot in &mut captures.inputs {
                slot.context = context;
                local.insert(
                    slot.name(self.file).to_owned(),
                    Value::Captured {
                        expression: slot.expression,
                        binding: slot.name,
                        context,
                        quoted: slot.quoted,
                    },
                );
            }
            for block in captures.blocks {
                local.insert(block.name().to_owned(), self.bind_inline(block));
            }
            for (name, nodes) in captures.groups {
                local.insert(name, self.group_view(&nodes)?);
            }
            if let Some(guard) = guard {
                let test = guard
                    .as_single_expr()
                    .ok_or_else(|| error(guard.span, "expected a static pattern guard"))?;
                let Value::Boolean(selected) = self.evaluate(tree, test, &local, context)? else {
                    return Err(error(
                        guard.span,
                        "a pattern guard must yield a static boolean",
                    ));
                };
                if !selected {
                    self.domain_inputs.truncate(inputs);
                    self.inline.truncate(blocks);
                    continue;
                }
            }
            for slot in captures.inputs {
                if self
                    .domain_inputs
                    .iter()
                    .any(|previous| previous.expression == slot.expression)
                {
                    return Err(error(slot.expression, "this input already has a binding"));
                }
                self.domain_inputs.push(slot);
            }
            return self.evaluate(tree, result, &local, context);
        }
        Err(Diagnostic::error(
            Code::E0303,
            group.span(),
            "no matching macro pattern",
        ))
    }
}
