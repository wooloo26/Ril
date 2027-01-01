use super::{Evaluator, Result, Value, error};
use crate::{ExpressionView, TemplateCall, TemplateData, TemplateInput};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::syntax::{Ast, Path};
use std::rc::Rc;

impl Value {
    pub(super) fn data(&self, span: Span) -> Result<TemplateData> {
        Ok(match self {
            Self::Integer(value) => TemplateData::Integer(value.clone()),
            Self::String(value, _) => TemplateData::String(value.to_string()),
            Self::Boolean(value) => TemplateData::Boolean(*value),
            Self::Tuple(items) => TemplateData::Tuple(
                items
                    .iter()
                    .map(|item| item.data(span))
                    .collect::<Result<_>>()?,
            ),
            Self::Sequence(items) => TemplateData::Sequence(
                items
                    .iter()
                    .map(|item| item.data(span))
                    .collect::<Result<_>>()?,
            ),
            Self::Record(fields) => TemplateData::Record(
                fields
                    .iter()
                    .map(|(key, value)| Ok((key.clone(), value.data(span)?)))
                    .collect::<Result<_>>()?,
            ),
            Self::Variant { tag, arity } => TemplateData::Record(
                [
                    ("tag".to_owned(), TemplateData::String(tag.to_string())),
                    ("arity".to_owned(), TemplateData::Integer((*arity).into())),
                ]
                .into(),
            ),
            _ => return Err(error(span, "a meta function requires static data")),
        })
    }

    pub(super) fn from_data(data: TemplateData) -> Self {
        match data {
            TemplateData::Integer(number) => Self::Integer(number),
            TemplateData::String(text) => Self::String(text.into(), None),
            TemplateData::Boolean(value) => Self::Boolean(value),
            TemplateData::Tuple(items) => {
                Self::Tuple(items.into_iter().map(Self::from_data).collect())
            }
            TemplateData::Sequence(elements) => {
                Self::Sequence(elements.into_iter().map(Self::from_data).collect())
            }
            TemplateData::Record(fields) => Self::Record(Rc::new(
                fields
                    .into_iter()
                    .map(|(key, value)| (key, Self::from_data(value)))
                    .collect(),
            )),
        }
    }
}

impl Evaluator<'_> {
    /// Send only structural contracts to the checker. Executable pieces and
    /// lexical environments are private to the expansion which created them.
    pub(super) fn argument_contract(&self, value: &Value) -> Option<crate::TemplateArgument<'_>> {
        use crate::TemplateArgument as Argument;
        Some(match value {
            Value::Record(fields) => Argument::Record(
                fields
                    .iter()
                    .map(|(name, field)| Some((name.clone(), self.argument_contract(field)?)))
                    .collect::<Option<_>>()?,
            ),
            Value::Tuple(items) => Argument::Tuple(
                items
                    .iter()
                    .map(|item| self.argument_contract(item))
                    .collect::<Option<_>>()?,
            ),
            Value::Sequence(items) => Argument::Array(
                items
                    .iter()
                    .map(|item| self.argument_contract(item))
                    .collect::<Option<_>>()?,
            ),
            Value::NamedGenerator(named) => Argument::Named(self.resolve(&named.path).ok()?),
            Value::Generator(callback) => Argument::Callback(callback.parameters.len()),
            Value::Quoted { ty, .. } => Argument::Quoted(*ty),
            other => Argument::Data(other.data(self.generated.authored).ok()?),
        })
    }

    pub(super) fn static_call(
        &mut self,
        tree: &Ast,
        path: &Path,
        values: &[Value],
    ) -> Result<Value> {
        let Some(evaluate) = &self.file.static_evaluator else {
            return Err(error(
                path.span,
                "expected a resolved macro or static helper",
            ));
        };
        let mut inputs = Vec::with_capacity(values.len());
        let mut has_views = false;
        for input in values {
            let observed = match input {
                Value::Quoted { .. } => Some(input),
                Value::Fragment(index) => self.observed_fragments.get(index),
                _ => None,
            };
            if let Some(Value::Quoted { expression, ty } | Value::Slot { expression, ty, .. }) =
                observed
            {
                if self.generic_parameter(*ty)
                    && self.active.first().is_none_or(|root| root.types.is_empty())
                {
                    return Err(Diagnostic::error(
                        Code::E0344,
                        self.site,
                        "supply the template type argument for this quoted input",
                    )
                    .with_label(
                        path.span,
                        "this static helper needs the type before expansion",
                    ));
                }
                inputs.push(TemplateInput::Quoted(*ty, ExpressionView(*expression)));
                has_views = true;
            } else {
                inputs.push(TemplateInput::Data(input.data(path.span)?));
            }
        }
        let site = self.file.origin(path.span).authored;
        let mut target = path.clone();
        let mut types = Vec::new();
        if let Some(name) = target.segments.last_mut() {
            for argument in name.arguments.drain(..) {
                let ty = argument.as_type_id().ok_or_else(|| {
                    Diagnostic::error(Code::E0306, site, "expected a static helper type argument")
                })?;
                types.push(ty);
            }
        }
        let bindings = if types.is_empty() && !has_views {
            Vec::new()
        } else {
            self.active
                .iter()
                .map(|call| {
                    call.types
                        .iter()
                        .map(|(name, binding)| (name.as_str(), (binding.tree.as_ref(), binding.ty)))
                        .collect()
                })
                .collect()
        };
        let call = TemplateCall {
            site,
            file: self.file,
            path: &target,
            tree,
            types,
            bindings,
        };
        let result = (evaluate.0)(call, inputs, self.remaining)?;
        // A static call leaves no reference in the generated syntax. Keep
        // only successful calls, once per authored site even inside a fold.
        self.static_helpers.entry(site).or_insert(target);
        Ok(Value::from_data(result))
    }
}
