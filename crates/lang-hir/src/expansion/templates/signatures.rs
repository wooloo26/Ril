//! Instantiate signature types against the lexical chain of macro calls.
//! Tokens are copied for the parser only after the AST has identified the
//! references to replace. Actual types retain the caller's name resolution.
use std::{collections::BTreeMap, sync::Arc};

use lang_source::span::Span;
use lang_syntax::{
    macro_syntax::{InputType, MacroDefinition, MacroParameterType},
    syntax::{Ast, Path, Type, TypeId},
    visit::{AstVisitor, walk_path},
};

use super::{Evaluator, Result, TypeBinding, TypeBindings, fragments::Piece};

struct References<'a> {
    parameters: &'a TypeBindings,
    replacements: BTreeMap<Span, TypeBinding>,
}

impl<'ast> AstVisitor<'ast> for References<'_> {
    fn visit_path(&mut self, tree: &'ast Ast, path: &'ast Path) {
        if let Some(head) = path.segments.first()
            && let Some(binding) = self.parameters.get(&head.name.value)
        {
            self.replacements.insert(head.name.span, binding.clone());
        }
        walk_path(self, tree, path);
    }
}

impl Evaluator<'_> {
    // A forwarded callback was checked at the outer call. Its authority
    // and result contract stay attached even if a fold never calls it.
    pub(super) fn forwarded_callback(
        &self,
        (previous, output): (&[InputType], TypeId),
        expected: &MacroParameterType,
        receiver: &TypeBindings,
        returns_data: bool,
    ) -> bool {
        let MacroParameterType::Generator {
            inputs,
            result,
            signature,
        } = expected
        else {
            return false;
        };
        if returns_data
            && !matches!(&self.file.ast.ty(*signature).value,
            Type::Callable(callable) if callable.result == Some(*result))
        {
            return false;
        }
        let outer = self.active.first().map(|frame| &frame.types);
        let compatible = |actual, expected| {
            actual == expected
                || self.same_callback_type(
                    &self.bound_input(actual, outer),
                    &self.bound_input(expected, Some(receiver)),
                )
        };
        previous.len() == inputs.len()
            && previous
                .iter()
                .zip(inputs)
                .all(|(a, b)| a.kind == b.kind && compatible(a.ty, b.ty))
            && compatible(output, *result)
    }

    // Infer a named generator at the point where its callable contract is
    // received. A fold with zero elements must check exactly the same type
    // relationships without executing the generator.
    pub(super) fn match_callback(
        &self,
        declaration: &MacroDefinition,
        bindings: &mut TypeBindings,
        inputs: &[InputType],
        result: TypeId,
        receiver: &TypeBindings,
    ) -> bool {
        let tree = &self.file.ast;
        if declaration.parameters.len() != inputs.len()
            || !self.generic_parameter(result)
                && super::result_position(tree, declaration.result)
                    != super::result_position(tree, result)
        {
            return false;
        }
        let matches = declaration
            .parameters
            .iter()
            .zip(inputs)
            .all(|(parameter, expected)| {
                matches!(&parameter.ty, MacroParameterType::Input(actual)
                if actual.kind == expected.kind
                && self.match_callback_type(actual.ty, expected.ty, bindings, receiver))
            });
        if !matches
            || (!declaration.generics.is_empty()
                || super::result_position(tree, declaration.result).is_some())
                && !self.match_callback_type(declaration.result, result, bindings, receiver)
        {
            return false;
        }
        declaration.generics.iter().all(|formal| {
            let Some(binding) = bindings.get(&formal.name.value) else {
                return true;
            };
            tree.generic_param_named_guards(formal)
                .into_iter()
                .all(|guard| {
                    self.file.static_evaluator.as_ref().is_some_and(|checker| {
                        checker
                            .1
                            .satisfies_guard(self.file, (&binding.tree, binding.ty), guard)
                    })
                })
        })
    }

    pub(super) fn match_callback_type(
        &self,
        actual: TypeId,
        expected: TypeId,
        bindings: &mut TypeBindings,
        receiver: &TypeBindings,
    ) -> bool {
        let tree = &self.file.ast;
        let expected_ty = tree.ty(expected);
        let expected_binding = if let Type::Named(path) = &expected_ty.value
            && let [parameter] = path.segments.as_slice()
            && self.generic_parameter(expected)
        {
            let Some(ty) = receiver.get(&parameter.name.value) else {
                // The receiver is polymorphic, e.g. the element type of each.
                return true;
            };
            ty.clone()
        } else {
            TypeBinding {
                tree: Arc::clone(tree),
                ty: expected,
                span: expected_ty.span,
            }
        };
        if let Type::Named(path) = &tree.ty(actual).value
            && let [parameter] = path.segments.as_slice()
            && self.generic_parameter(actual)
        {
            let Some(bound) = bindings.get(&parameter.name.value) else {
                bindings.insert(parameter.name.value.clone(), expected_binding);
                return true;
            };
            return self.same_callback_type(bound, &expected_binding);
        }
        if Arc::ptr_eq(&expected_binding.tree, tree) {
            match (&tree.ty(actual).value, &tree.ty(expected_binding.ty).value) {
                (Type::Array(left, a), Type::Array(right, b))
                    if left.is_plain() && right.is_plain() =>
                {
                    return self.match_callback_type(*a, *b, bindings, receiver);
                }
                (Type::Option(a), Type::Option(b)) => {
                    return self.match_callback_type(*a, *b, bindings, receiver);
                }
                (Type::Result(ok, err), Type::Result(expected_ok, expected_err)) => {
                    return self.match_callback_type(*ok, *expected_ok, bindings, receiver)
                        && self.match_callback_type(*err, *expected_err, bindings, receiver);
                }
                (
                    Type::Record {
                        fields: a,
                        tail: None,
                    },
                    Type::Record {
                        fields: b,
                        tail: None,
                    },
                ) => {
                    return a.len() == b.len()
                        && a.iter().all(|field| {
                            field.storage.is_plain()
                                && b.iter()
                                    .find(|other| field.name.value == other.name.value)
                                    .is_some_and(|other| {
                                        other.storage.is_plain()
                                            && self.match_callback_type(
                                                field.ty, other.ty, bindings, receiver,
                                            )
                                    })
                        });
                }
                (Type::Tuple(xs), Type::Tuple(ys)) if xs.len() == ys.len() => {
                    return xs.iter().zip(ys).all(|((s, x), (t, y))| {
                        s.is_plain()
                            && t.is_plain()
                            && self.match_callback_type(*x, *y, bindings, receiver)
                    });
                }
                (Type::Named(a), Type::Named(b))
                    if super::result_position(tree, actual).is_some()
                        && super::result_position(tree, actual)
                            == super::result_position(tree, expected_binding.ty) =>
                {
                    let (Some(left), Some(right)) = (a.segments.last(), b.segments.last()) else {
                        return false;
                    };
                    return left.arguments.len()==right.arguments.len() && left.arguments.iter().zip(&right.arguments).all(|(a,b)| {
                            matches!((a.as_type_id(),b.as_type_id()),(Some(a),Some(b)) if self.match_callback_type(a,b,bindings,receiver))
                        });
                }
                _ => {}
            }
            return self.compatible_type(actual, expected_binding.ty);
        }
        self.same_callback_type(
            &TypeBinding {
                tree: Arc::clone(tree),
                ty: actual,
                span: tree.ty(actual).span,
            },
            &expected_binding,
        )
    }

    pub(super) fn same_callback_type(&self, left: &TypeBinding, right: &TypeBinding) -> bool {
        if Arc::ptr_eq(&left.tree, &self.file.ast) && Arc::ptr_eq(&right.tree, &self.file.ast) {
            return self.compatible_type(left.ty, right.ty);
        }
        self.file
            .static_evaluator
            .as_ref()
            .and_then(|checker| {
                checker
                    .1
                    .same_input(self.file, (&left.tree, left.ty), (&right.tree, right.ty))
            })
            .unwrap_or(false)
    }

    pub(super) fn signature_type(
        &mut self,
        tree: &Ast,
        ty: TypeId,
        depth: usize,
        pieces: &mut Vec<Piece>,
    ) -> Result<()> {
        let span = tree.ty(ty).span;
        let tokens = self.file.tokens_in(span);
        self.spend(span, tokens.len())?;
        let Some(frame) = depth
            .checked_sub(1)
            .and_then(|index| self.active.get(index))
        else {
            for &token in tokens {
                pieces.push(Piece::Inserted(
                    token.kind,
                    token.text(self.file.source()).to_owned(),
                    token.tight_left,
                    self.file.origin(token.span),
                ));
            }
            return Ok(());
        };
        let context = frame.context;
        let mut references = References {
            parameters: &frame.types,
            replacements: BTreeMap::new(),
        };
        references.visit_ty(tree, ty);
        let replacements = references.replacements;
        for &token in tokens {
            if let Some(binding) = replacements.get(&token.span) {
                // A supplied argument belongs to the enclosing call, not
                // this invocation, even when both parameters share a name.
                let parent = self
                    .active
                    .iter()
                    .take(depth.saturating_sub(1))
                    .rposition(|frame| {
                        frame.span.file == binding.span.file
                            && frame.span.start <= binding.span.start
                            && binding.span.end <= frame.span.end
                    })
                    .map_or(0, |index| index + 1);
                self.signature_type(&binding.tree, binding.ty, parent, pieces)?;
            } else {
                pieces.push(Piece::Source(token, context));
            }
        }
        Ok(())
    }
}
