use std::collections::{BTreeMap, BTreeSet};

use lang_hir::DefinitionId;
use lang_source::span::Span;
use lang_ty::{
    Value,
    tir::{TirExpr, TirExprId},
};

use super::{Builder, Result, Work};
use crate::{FunctionId, Instruction, Register, RuntimeOp, Target};

impl Builder<'_, '_> {
    pub(super) fn named_captures(&self, id: DefinitionId) -> Vec<DefinitionId> {
        self.tir()
            .function(id)
            .map(|f| f.captures.clone())
            .unwrap_or_default()
    }

    pub(super) fn named_tail_captures(&self, id: DefinitionId) -> Vec<DefinitionId> {
        if self.global.is_top_level(id) {
            return Vec::new();
        }
        let (members, _) = self.global.monomorphic_tail_scc(id, &self.types);
        if members.len() <= 1 {
            return self.named_captures(id);
        }
        let mut cap_set = BTreeSet::new();
        for (m, _) in members {
            cap_set.extend(self.named_captures(m));
        }
        cap_set.into_iter().collect()
    }

    pub(super) fn environment(&mut self, captures: &[DefinitionId]) -> Register {
        if captures.is_empty() {
            return self.unit();
        }
        let values: Vec<Register> = captures
            .iter()
            .filter_map(|id| self.locals.get(id).copied())
            .collect();
        self.build_tuple_in(values, self.arena_depth > 0)
    }

    /// Builds a strictly-scoped stack-resident environment tuple (`FLAG_UNMANAGED`) for
    /// synchronous fork-join thunks (`Par::join`) on native/C11 targets so stack-resident
    /// captures such as `Array::split_mut` views never enter a GC-heap tuple even in `@gc` code.
    pub(super) fn scoped_stack_environment(&mut self, captures: &[DefinitionId]) -> Register {
        if captures.is_empty() {
            return self.unit();
        }
        let values: Vec<Register> = captures
            .iter()
            .filter_map(|id| self.locals.get(id).copied())
            .collect();
        if self.global.supports_stack_flat() && !values.is_empty() && values.len() <= 64 {
            let mut ptr_mask = 0u64;
            for (i, &item) in values.iter().enumerate() {
                if self.reg_may_be_nested_ptr(item) {
                    ptr_mask |= 1u64 << i;
                }
            }
            let tuple = self.instruction(Instruction::StackCompositeInit {
                kind: crate::StackCompositeKind::Tuple,
                len: values.len(),
                aux: 0,
                ptr_mask,
            });
            for (idx, item) in values.into_iter().enumerate() {
                let key = self.integer(&idx.to_string());
                self.runtime(RuntimeOp::Store, vec![tuple, key, item]);
            }
            return tuple;
        }
        self.build_tuple_in(values, self.arena_depth > 0)
    }

    pub(super) fn box_closure(
        &mut self,
        id: FunctionId,
        arity: usize,
        environment: Register,
    ) -> Register {
        let address = self.instruction(Instruction::FunctionAddress(id));
        let arity = self.instruction(Instruction::RawU64(
            u64::try_from(arity).unwrap_or(u64::MAX),
        ));
        self.runtime(RuntimeOp::Closure, vec![address, arity, environment])
    }

    pub(super) fn invoke_closure(&mut self, closure: Register, args: Vec<Register>) -> Register {
        let arity = self.instruction(Instruction::RawU64(
            u64::try_from(args.len()).unwrap_or(u64::MAX),
        ));
        let address = self.runtime(RuntimeOp::ClosureAddress, vec![closure, arity]);
        let environment = self.runtime(RuntimeOp::ClosureEnvironment, vec![closure]);
        self.invoke(
            Target::Indirect {
                address,
                environment,
            },
            args,
            false,
        )
    }

    pub(super) fn collect_captures_in_spans(
        &self,
        spans: impl IntoIterator<Item = Span>,
    ) -> Vec<DefinitionId> {
        let mut referenced: Vec<DefinitionId> = spans
            .into_iter()
            .flat_map(|span| self.global.typed.hir.references_within(span))
            .map(|(_, def)| def)
            .collect();
        let mut capture = BTreeSet::new();
        let mut visited_fns = BTreeSet::new();
        while let Some(def) = referenced.pop() {
            if self.locals.contains_key(&def) {
                capture.insert(def);
            } else if visited_fns.insert(def) {
                let info = self.global.typed.hir.definition(def);
                if matches!(info.kind, lang_hir::DefinitionKind::Function) {
                    for up_def in self.named_tail_captures(def) {
                        referenced.push(up_def);
                    }
                }
            }
        }
        capture.into_iter().collect()
    }

    pub(super) fn lift(
        &mut self,
        id: TirExprId,
        arguments: Option<&BTreeMap<DefinitionId, Value>>,
    ) -> Result<Register> {
        self.lift_with_tail_resume(id, arguments, None)
    }

    pub(super) fn lift_with_tail_resume(
        &mut self,
        mut id: TirExprId,
        arguments: Option<&BTreeMap<DefinitionId, Value>>,
        tail_resume_k: Option<DefinitionId>,
    ) -> Result<Register> {
        while let TirExpr::Transparent(inner) = &self.tir().expr(id).kind {
            id = *inner;
        }
        let node = self.tir().expr(id);
        let span = node.span;
        let capture = self.collect_captures_in_spans(std::iter::once(span));
        let environment = self.environment(&capture);
        if let Some(consumed) = self
            .global
            .typed
            .closure_consumed_linear
            .get(&span)
            .cloned()
        {
            for def_id in consumed {
                self.disarm_linear_defer(def_id);
            }
        }
        let mut statics = self.statics.clone();
        if let Some(arguments) = arguments {
            statics.extend(arguments.clone());
        }
        let arity = match &node.kind {
            TirExpr::Closure { params, .. } => params.iter().filter(|param| !param.is_meta).count(),
            TirExpr::Accessor(_) => 1,
            _ => 0,
        };
        let work = Work::Closure {
            expr: id,
            captures: capture,
            types: self.types.clone(),
            statics,
            tail_resume_k,
            alloc_mode: self.alloc_mode,
        };
        let function = self.global.queue_inherited(work, &self.mono_chain);
        Ok(self.box_closure(function, arity, environment))
    }
}
