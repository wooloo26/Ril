use lang_source::span::Span;
use lang_ty::tir::{TirPat, TirPatId};

use super::{BlockId, Builder, Register, Result, Terminator};
use crate::RuntimeOp;

impl Builder<'_, '_> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn test_slice(
        &mut self,
        text: bool,
        before: &[TirPatId],
        rest: Option<TirPatId>,
        after: &[TirPatId],
        text_before: Option<&str>,
        text_after: Option<&str>,
        span: Span,
        value: Register,
        yes: BlockId,
        no: BlockId,
    ) -> Result<()> {
        if text {
            let prefix = text_before
                .ok_or_else(|| self.unsupported(span, "invalid string slice fragment"))?;
            if rest.is_none() {
                let expected = self.string(prefix);
                let condition = self.runtime(RuntimeOp::BytesEq, vec![value, expected]);
                self.terminate(Terminator::Branch { condition, yes, no });
                return Ok(());
            }
            let suffix = text_after
                .ok_or_else(|| self.unsupported(span, "invalid string slice fragment"))?;
            self.test_slice_length(
                value,
                prefix.chars().count() + suffix.chars().count(),
                true,
                no,
            );
            if !prefix.is_empty() {
                let prefix = self.string(prefix);
                let starts = self.runtime(RuntimeOp::StrStartsWith, vec![value, prefix]);
                self.continue_slice_test(starts, no);
            }
            if suffix.is_empty() {
                self.terminate(Terminator::Jump(yes, Vec::new()));
            } else {
                let suffix = self.string(suffix);
                let condition = self.runtime(RuntimeOp::StrEndsWith, vec![value, suffix]);
                self.terminate(Terminator::Branch { condition, yes, no });
            }
            return Ok(());
        }

        let length = self.test_slice_length(value, before.len() + after.len(), rest.is_some(), no);
        for (item, index, from_end) in slice_indices(before, after) {
            let part = self.slice_element(value, length, index, from_end);
            let next = self.block(0);
            self.test_pattern(item, part, next, no)?;
            self.current = Some(next);
        }
        self.terminate(Terminator::Jump(yes, Vec::new()));
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn bind_slice(
        &mut self,
        text: bool,
        before: &[TirPatId],
        rest: Option<TirPatId>,
        after: &[TirPatId],
        text_before: Option<&str>,
        text_after: Option<&str>,
        span: Span,
        value: Register,
    ) -> Result<()> {
        let length = self.runtime(RuntimeOp::Len, vec![value]);
        if !text {
            for (item, index, from_end) in slice_indices(before, after) {
                let part = self.slice_element(value, length, index, from_end);
                self.bind(item, part)?;
            }
        }
        if let Some(rest) = rest
            && matches!(self.tir().pat(rest).kind, TirPat::Rest(Some(_)))
        {
            let (start, trailing) = if text {
                let pre = text_before
                    .ok_or_else(|| self.unsupported(span, "invalid string slice fragment"))?;
                let suf = text_after
                    .ok_or_else(|| self.unsupported(span, "invalid string slice fragment"))?;
                (pre.chars().count(), suf.chars().count())
            } else {
                (before.len(), after.len())
            };
            let start = self.integer(&start.to_string());
            let end = self.subtract_offset(length, trailing);
            let exclusive = self.boolean(false);
            let slice = self.runtime(RuntimeOp::Slice, vec![value, start, end, exclusive]);
            self.bind(rest, slice)?;
        }
        Ok(())
    }

    fn test_slice_length(
        &mut self,
        value: Register,
        fixed: usize,
        rest: bool,
        no: BlockId,
    ) -> Register {
        let length = self.runtime(RuntimeOp::Len, vec![value]);
        let fixed = self.integer(&fixed.to_string());
        let condition = self.instruction(crate::Instruction::IntBinOp {
            op: if rest {
                crate::IntBinOp::Ge
            } else {
                crate::IntBinOp::Eq
            },
            left: length,
            right: fixed,
        });
        self.continue_slice_test(condition, no);
        length
    }

    fn continue_slice_test(&mut self, condition: Register, no: BlockId) {
        let next = self.block(0);
        self.terminate(Terminator::Branch {
            condition,
            yes: next,
            no,
        });
        self.current = Some(next);
    }

    fn slice_element(
        &mut self,
        value: Register,
        length: Register,
        index: usize,
        from_end: bool,
    ) -> Register {
        let key = if from_end {
            self.subtract_offset(length, index)
        } else {
            self.integer(&index.to_string())
        };
        self.runtime(RuntimeOp::Load, vec![value, key])
    }

    fn subtract_offset(&mut self, length: Register, offset: usize) -> Register {
        if offset == 0 {
            return length;
        }
        let offset = self.integer(&offset.to_string());
        self.instruction(crate::Instruction::IntBinOp {
            op: crate::IntBinOp::Sub,
            left: length,
            right: offset,
        })
    }
}

fn slice_indices<'a>(
    before: &'a [TirPatId],
    after: &'a [TirPatId],
) -> impl Iterator<Item = (TirPatId, usize, bool)> + 'a {
    before
        .iter()
        .copied()
        .enumerate()
        .map(|(index, item)| (item, index, false))
        .chain(
            after
                .iter()
                .copied()
                .zip((1..=after.len()).rev())
                .map(|(item, offset)| (item, offset, true)),
        )
}
