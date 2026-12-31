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
    /// synchronous fork-join thunks (`Parallel::join`) on native/C11 targets so stack-resident
    /// captures such as `Array::split_mut` views never enter a GC-heap tuple even in `@gc` code.
    pub(super) fn scoped_stack_values(
        &mut self,
        target: FunctionId,
        values: Vec<Register>,
    ) -> Register {
        if values.is_empty() {
            return self.unit();
        }
        if self.global.supports_stack_flat() {
            // This environment is never copied by value or returned via
            // sret. It needs no deep-copy mask, even for >64 captures.
            let tuple = self.instruction(Instruction::StackCompositeInit {
                kind: crate::StackCompositeKind::ScopedEnvironment(target),
                len: values.len(),
                aux: 0,
                ptr_mask: 0,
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
        let explicit_no_gc = |ty: &lang_ty::Ty| {
            matches!(ty.base_ty(), lang_ty::Ty::Callable(cb)
            if cb.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Gc))
        };
        let strict = self.global.supports_stack_flat()
            && (node.ty.as_ref().is_some_and(explicit_no_gc)
                || self
                    .global
                    .typed
                    .callable_expectations
                    .get(&span)
                    .is_some_and(explicit_no_gc));
        let work = Work::Closure {
            expr: id,
            captures: capture,
            types: self.types.clone(),
            statics,
            tail_resume_k,
            alloc_mode: if strict {
                super::AllocMode::Stack
            } else {
                self.alloc_mode
            },
        };
        let function = self.global.queue_inherited(work, &self.mono_chain);
        Ok(self.box_closure(function, arity, environment))
    }
}
