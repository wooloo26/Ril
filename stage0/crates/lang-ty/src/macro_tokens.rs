//! Storage for the plain []Macro::Token passed to a static consumer.
//! Only already-bound inputs participate. The separator has no grammar here.
use crate::{
    StaticArray, Value,
    eval::{Budget, Eval},
};
use lang_source::span::Span;
use num_bigint::{BigInt, Sign};
use std::{borrow::Cow, ops::Range, sync::Arc};

fn tag(name: &str, value: Value) -> Value {
    Value::Tag(name.into(), vec![value])
}

fn input(index: usize) -> Value {
    tag("Input", Value::Int(index.into()))
}

fn word(text: &str) -> Value {
    tag("Word", Value::Str(text.into()))
}

#[derive(Debug)]
struct Segment {
    offset: usize,
    data: Data,
}

#[derive(Debug)]
enum Data {
    One(Value),
    Inputs {
        first: usize,
        end: usize,
        separator: Option<String>,
    },
}

// Delay one word so extending a separated run requires no allocation.
#[derive(Default)]
pub(crate) struct Builder<'a> {
    segments: Vec<Segment>,
    pending: Option<&'a str>,
    len: usize,
}

impl<'a> Builder<'a> {
    fn push(&mut self, data: Data) {
        self.segments.push(Segment {
            offset: self.len,
            data,
        });
        self.len += 1;
    }

    fn flush(&mut self) {
        if let Some(text) = self.pending.take() {
            self.push(Data::One(word(text)));
        }
    }

    pub(crate) fn word(&mut self, text: &'a str) {
        self.flush();
        self.pending = Some(text);
    }

    pub(crate) fn number(&mut self, number: BigInt) {
        self.flush();
        self.push(Data::One(tag("Number", Value::Int(number))));
    }

    pub(crate) fn parentheses(&mut self, nodes: StaticArray) {
        self.flush();
        self.push(Data::One(tag("Parentheses", Value::Array(nodes))));
    }

    pub(crate) fn brackets(&mut self, nodes: StaticArray) {
        self.flush();
        self.push(Data::One(tag("Brackets", Value::Array(nodes))));
    }

    pub(crate) fn input(&mut self, index: usize) {
        if let Some(Segment {
            data:
                Data::Inputs {
                    first,
                    end,
                    separator,
                },
            ..
        }) = self.segments.last_mut()
            && *end == index
            && (*end - *first == 1 || separator.as_deref() == self.pending)
        {
            if *end - *first == 1 {
                *separator = self.pending.map(str::to_owned);
            }
            *end += 1;
            self.len += 1 + usize::from(self.pending.take().is_some());
            return;
        }
        self.flush();
        self.push(Data::Inputs {
            first: index,
            end: index + 1,
            separator: None,
        });
    }

    pub(crate) fn finish(mut self) -> StaticArray {
        self.flush();
        if self.len == self.segments.len() {
            return self
                .segments
                .into_iter()
                .map(|segment| match segment.data {
                    Data::One(value) => value,
                    Data::Inputs { first, .. } => input(first),
                })
                .collect();
        }
        StaticArray::tokens(TokenView {
            segments: self.segments.into(),
            range: 0..self.len,
        })
    }
}

#[derive(Clone, Debug)]
pub(crate) struct TokenView {
    segments: Arc<[Segment]>,
    range: Range<usize>,
}

impl TokenView {
    pub(crate) fn len(&self) -> usize {
        self.range.len()
    }

    pub(crate) fn slice(&self, range: Range<usize>) -> Self {
        Self {
            segments: self.segments.clone(),
            range: self.range.start + range.start..self.range.start + range.end,
        }
    }

    fn locate(&self, index: usize) -> Option<usize> {
        self.segments
            .partition_point(|s| s.offset <= index)
            .checked_sub(1)
    }

    pub(crate) fn get(&self, index: usize) -> Option<Cow<'_, Value>> {
        if index >= self.len() {
            return None;
        }
        let absolute = self.range.start + index;
        let segment = self.segments.get(self.locate(absolute)?)?;
        let offset = absolute - segment.offset;
        Some(match &segment.data {
            Data::One(value) => Cow::Borrowed(value),
            Data::Inputs {
                separator: Some(separator),
                ..
            } if offset % 2 == 1 => Cow::Owned(word(separator)),
            Data::Inputs {
                first, separator, ..
            } => Cow::Owned(input(
                first + offset / (1 + usize::from(separator.is_some())),
            )),
        })
    }

    // Clip each physical segment to this logical slice. Only an outer
    // boundary can cut through a pair of slots and leave an unpaired word.
    fn parts(&self) -> impl Iterator<Item = Part<'_>> {
        let start = self.locate(self.range.start).unwrap_or_default();
        self.segments
            .iter()
            .skip(start)
            .take_while(|segment| !self.range.is_empty() && segment.offset < self.range.end)
            .map(|segment| match &segment.data {
                Data::One(value) => Part::One(value),
                Data::Inputs {
                    first,
                    end,
                    separator,
                } => {
                    let step = 1 + usize::from(separator.is_some());
                    let lo = self.range.start.saturating_sub(segment.offset);
                    let hi = (self.range.end - segment.offset).min((end - first - 1) * step + 1);
                    let slots = first + lo.div_ceil(step)..first + hi.div_ceil(step);
                    let words = hi - lo - slots.len();
                    Part::Inputs {
                        aligned: words == 0 || words + 1 == slots.len(),
                        slots,
                        separator: separator.as_deref().filter(|_| words != 0),
                    }
                }
            })
    }

    /// The only varying payload in a run is a consecutive integer.
    /// The bridge accepts plain integers and constant intervals, so
    /// validate both extremes and every distinct separator it can expose.
    pub(crate) fn check<E>(&self, mut check: impl FnMut(&Value) -> Result<(), E>) -> Result<(), E> {
        for part in self.parts() {
            match part {
                Part::One(value) => check(value)?,
                Part::Inputs {
                    slots, separator, ..
                } => {
                    if !slots.is_empty() {
                        check(&input(slots.start))?;
                    }
                    if let Some(text) = separator {
                        check(&word(text))?;
                    }
                    if slots.len() > 1 {
                        check(&input(slots.end - 1))?;
                    }
                }
            }
        }
        Ok(())
    }
}

enum Part<'a> {
    One(&'a Value),
    Inputs {
        slots: Range<usize>,
        separator: Option<&'a str>,
        aligned: bool,
    },
}

struct Run {
    first: BigInt,
    end: BigInt,
    separator: Option<String>,
}

fn none() -> Value {
    Value::Tag("None".into(), vec![])
}

impl Run {
    fn result(self) -> Value {
        let separator = self
            .separator
            .map_or_else(none, |s| tag("Some", Value::Str(s)));
        tag(
            "Some",
            Value::Record(
                [
                    ("first".into(), Value::Int(self.first)),
                    ("end".into(), Value::Int(self.end)),
                    ("separator".into(), separator),
                ]
                .into(),
            ),
        )
    }
}

pub(crate) fn input_run(nodes: &StaticArray, fuel: &mut Budget, site: Span) -> Eval {
    if nodes.len() < 2 {
        return Ok(none());
    }
    match nodes.token_view() {
        Some(view) => recognize(view.parts(), fuel, site),
        None => recognize(nodes.as_values().iter().map(Part::One), fuel, site),
    }
}

// The first pair determines the separator (including no separator).
// A slice can span a partial run, a word, and another long run. Consume
// those parts directly without allocating any of their interior tokens.
fn recognize<'a>(parts: impl Iterator<Item = Part<'a>>, fuel: &mut Budget, site: Span) -> Eval {
    let mut run: Option<Run> = None;
    let mut pending = None;
    for (position, part) in parts.enumerate() {
        // The intrinsic dispatch paid for the first part.
        if position > 0 {
            fuel.step(site)?;
        }
        let (first, end, separator) = match part {
            Part::Inputs {
                slots,
                separator,
                aligned: true,
            } if !slots.is_empty() => (
                BigInt::from(slots.start),
                BigInt::from(slots.end),
                separator,
            ),
            Part::One(Value::Tag(kind, fields)) => match (kind.as_str(), fields.as_slice()) {
                ("Input", [Value::Int(index)]) if index.sign() != Sign::Minus => {
                    (index.clone(), index + 1, None)
                }
                ("Word", [Value::Str(text)]) if run.is_some() && pending.is_none() => {
                    pending = Some(text.as_str());
                    continue;
                }
                _ => return Ok(none()),
            },
            _ => return Ok(none()),
        };
        if let Some(current) = &mut run {
            if first != current.end {
                return Ok(none());
            }
            let between = pending.take();
            if &current.first + 1 == current.end {
                current.separator = between.map(str::to_owned);
            }
            if between != current.separator.as_deref() || (first + 1 != end && separator != between)
            {
                return Ok(none());
            }
            current.end = end;
        } else {
            run = Some(Run {
                first,
                end,
                separator: separator.map(str::to_owned),
            });
        }
    }
    if pending.is_some() {
        return Ok(none());
    }
    Ok(run.map_or_else(none, Run::result))
}

#[cfg(test)]
mod tests {
    use super::*;

    // Different separators, adjacent inputs and ordinary words deliberately
    // meet at the boundaries. Query every subrange, including off-centre tails.
    #[test]
    fn subranges_match_explicit_tokens() -> Result<(), &'static str> {
        let mut builder = Builder::default();
        let mut expected = Vec::new();
        let mut index = 5;
        for separator in [Some("plus"), None, Some("or"), Some("|")] {
            for _ in 0..4 {
                if let Some(text) = separator {
                    builder.word(text);
                    expected.push(word(text));
                }
                builder.input(index);
                expected.push(input(index));
                index += 1;
            }
        }
        builder.word("end");
        expected.push(word("end"));
        let compact = builder.finish();
        assert!(compact.token_view().is_some());
        let query = |array: &StaticArray| {
            input_run(array, &mut Budget::new(100), Span::default()).map_err(|_| "query failed")
        };
        for start in 0..=expected.len() {
            for end in start..=expected.len() {
                let view = compact.slice(start..end).ok_or("invalid subrange")?;
                let dense =
                    StaticArray::from(expected.get(start..end).ok_or("expected tokens")?.to_vec());
                assert_eq!(view, dense, "{start}..{end}");
                assert_eq!(format!("{view:?}"), format!("{dense:?}"));
                assert_eq!(query(&view)?, query(&dense)?, "{start}..{end}");
                let mut samples = Vec::new();
                view.token_view()
                    .ok_or("slice lost its shared storage")?
                    .check(|item| {
                        samples.push(item.clone());
                        Ok::<_, &'static str>(())
                    })?;
                // The bridge must see exactly the words in this slice and
                // both extremes of each consecutive integer payload.
                let summary = |items: &StaticArray| {
                    let mut indices = Vec::new();
                    let mut words = Vec::new();
                    for item in items.iter() {
                        if let Value::Tag(kind, fields) = item.as_ref() {
                            match (kind.as_str(), fields.as_slice()) {
                                ("Input", [Value::Int(n)]) => indices.push(n.clone()),
                                ("Word", [Value::Str(s)]) => words.push(s.clone()),
                                _ => panic!("invalid token"),
                            }
                        }
                    }
                    words.sort();
                    words.dedup();
                    (words, indices.first().cloned(), indices.last().cloned())
                };
                assert_eq!(summary(&samples.into()), summary(&dense), "{start}..{end}");
            }
        }
        Ok(())
    }

    #[test]
    fn a_slice_crossing_runs_does_not_scan_each_input() -> Result<(), &'static str> {
        let mut builder = Builder::default();
        builder.input(0);
        builder.input(1);
        for i in 2..1024 {
            builder.word("next");
            builder.input(i);
        }
        let tokens = builder.finish();
        let slice = tokens.slice(1..tokens.len()).ok_or("bad slice")?;
        let actual = input_run(&slice, &mut Budget::new(2), Span::default())
            .map_err(|_| "unexpected linear scan")?;
        assert_eq!(
            actual,
            Run {
                first: 1.into(),
                end: 1024.into(),
                separator: Some("next".into())
            }
            .result()
        );
        Ok(())
    }

    #[test]
    fn long_run_stays_compact_until_a_write() -> Result<(), &'static str> {
        let mut builder = Builder::default();
        for index in 0..1024 {
            if index > 0 {
                builder.word("plus");
            }
            builder.input(index);
        }
        let tokens = builder.finish();
        let mut inner = tokens.slice(4..2045).ok_or("bad slice")?;
        assert_eq!(
            inner.token_view().ok_or("expected a view")?.segments.len(),
            1
        );
        let mut fuel = Budget::new(0);
        let run =
            input_run(&inner, &mut fuel, Span::default()).map_err(|_| "query scanned the run")?;
        assert_eq!(
            run,
            Run {
                first: 2.into(),
                end: 1023.into(),
                separator: Some("plus".into())
            }
            .result()
        );
        assert_eq!(
            inner.clone().into_iter().take(2).collect::<Vec<_>>(),
            [input(2), word("plus")]
        );
        *inner.make_mut().first_mut().ok_or("empty")? = input(10);
        assert!(inner.token_view().is_none());
        assert_eq!(tokens.get(4).as_deref(), Some(&input(2)));
        assert!(input_run(&inner, &mut fuel, Span::default()).is_err());
        Ok(())
    }
}
