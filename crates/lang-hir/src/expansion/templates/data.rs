use super::{Evaluator, Result, Value, error};
use crate::TemplateData;
use lang_source::span::Span;
use lang_syntax::syntax::Path;
use std::rc::Rc;

impl Value {
    pub(super) fn data(&self, span: Span) -> Result<TemplateData> {
        Ok(match self {
            Self::Integer(value) => TemplateData::Integer(value.clone()),
            Self::String(value) => TemplateData::String(value.to_string()),
            Self::Boolean(value) => TemplateData::Boolean(*value),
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

    fn from_data(data: TemplateData) -> Self {
        match data {
            TemplateData::Integer(number) => Self::Integer(number),
            TemplateData::String(text) => Self::String(text.into()),
            TemplateData::Boolean(value) => Self::Boolean(value),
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
    pub(super) fn static_call(&mut self, path: &Path, values: &[Value]) -> Result<Value> {
        let Some(evaluate) = &self.file.static_evaluator else {
            return Err(error(
                path.span,
                "expected a resolved macro or static helper",
            ));
        };
        let inputs = values
            .iter()
            .map(|input| input.data(path.span))
            .collect::<Result<_>>()?;
        let site = self.file.origin(path.span).authored;
        let result = (evaluate.0)(site, path, inputs, self.remaining)?;
        // A static call leaves no reference in the generated syntax. Keep
        // only successful calls, once per authored site even inside a fold.
        self.static_helpers
            .entry(site)
            .or_insert_with(|| path.clone());
        Ok(Value::from_data(result))
    }
}
