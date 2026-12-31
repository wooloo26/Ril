//! The fork ABI is binary. Prepare every leaf in the caller, including its
//! destination, before launching a balanced tree. Internal thunks only fork
//! their children. They never assemble or copy an intermediate result tuple.
use std::collections::BTreeMap;

use lang_source::span::Span;
use lang_ty::{
    JoinShape, Ty,
    tir::{TirExpr, TirExprId},
};

use super::{AllocMode, Builder, Result, Work};
use crate::{FunctionId, Instruction, Register, RuntimeOp, StackArrayElem, Target};

/// Code for one internal node. Inline thunks stay statically identifiable
/// so the memory verifier sees their address only as a fork operand.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct Fork {
    pub span: Span,
    pub mode: AllocMode,
    pub start: usize,
    pub len: usize,
    pub left: FunctionId,
    pub right: FunctionId,
    flags: u64,
}

struct PreparedBranch {
    function: FunctionId,
    captures: Vec<Register>,
    sret: u32,
}

#[derive(Clone, Copy)]
struct Branch {
    function: FunctionId,
    env: Register,
    output: Register,
    sret: u32,
}

impl Branch {
    fn flags(self) -> u64 {
        // All leaves and interior nodes use the fork-thunk ABI.
        4 | u64::from(self.sret != 0)
    }
}

fn result_slot<'a>(output: &'a Ty, labels: &[String], index: usize) -> Option<&'a Ty> {
    let slot = match output.base_ty() {
        Ty::Tuple(members) => members.get(index),
        Ty::Record(fields, _) => labels.get(index).and_then(|key| fields.get(key)),
        Ty::Array(item) => Some(item.as_ref()),
        _ => None,
    };
    slot.map(|member| &member.ty)
}

impl Builder<'_, '_> {
    fn fork_mode(&self) -> AllocMode {
        match self.alloc_mode {
            AllocMode::Arena => AllocMode::Stack,
            other => other,
        }
    }

    /// A stored callback is evaluated in the caller. Invoke the captured
    /// value in a thunk so normal closure dispatch and stack returns apply
    /// even when the scheduler is the only user of its address.
    fn prepare_branch(
        &mut self,
        expr: TirExprId,
        result: &Ty,
        slot: usize,
        stored: Option<Register>,
    ) -> Result<PreparedBranch> {
        let node = self.tir().expr(expr);
        let mut stored = stored;
        let captures = match &node.kind {
            _ if stored.is_some() => Vec::new(),
            TirExpr::Closure { params, .. } if params.is_empty() => {
                self.collect_captures_in_spans(std::iter::once(node.span))
            }
            // A known function can be called directly by a fork thunk.
            // Captures, type arguments and static arguments are fixed here.
            // Boxing its address would require a GC closure in strict code.
            TirExpr::Path { def: Some(id), .. }
                if matches!(
                    self.global.typed.hir.definition(*id).kind,
                    lang_hir::DefinitionKind::Function | lang_hir::DefinitionKind::Primitive(_)
                ) =>
            {
                self.named_tail_captures(*id)
            }
            _ => {
                stored = Some(self.expr(expr)?);
                Vec::new()
            }
        };
        let alloc_mode = self.fork_mode();
        let sret_bytes = if alloc_mode == AllocMode::Stack && self.global.supports_stack_flat() {
            self.global
                .typed
                .branch_sret_bytes(result)
                .or_else(|| self.tir_expr_flat_sret_bytes(expr))
                .and_then(|n| u32::try_from(n).ok())
                .unwrap_or(0)
        } else {
            0
        };
        let contents = if let Some(closure) = stored {
            vec![closure]
        } else {
            captures
                .iter()
                .filter_map(|id| self.locals.get(id).copied())
                .collect()
        };
        if stored.is_none()
            && let Some(consumed) = self
                .global
                .typed
                .closure_consumed_linear
                .get(&node.span)
                .cloned()
        {
            for id in consumed {
                self.disarm_linear_defer(id);
            }
        }
        let id = self.global.queue_inherited(
            Work::ParThunk {
                expr,
                stored_slot: stored.map(|_| slot),
                captures,
                types: self.types.clone(),
                statics: self.statics.clone(),
                alloc_mode,
                sret_bytes,
            },
            &self.mono_chain,
        );
        Ok(PreparedBranch {
            function: id,
            captures: contents,
            sret: sret_bytes,
        })
    }

    /// Only environment and destination pointers cross a static fork.
    /// Every child writes to a different slot in the original caller's frame,
    /// which outlives all workers even when one of the callbacks panics.
    fn subtree(&mut self, branches: &[Branch], span: Span, start: usize) -> Branch {
        if let [leaf] = branches {
            return *leaf;
        }
        let (l, r) = branches.split_at(branches.len() / 2);
        let left = self.subtree(l, span, start);
        let right = self.subtree(r, span, start + l.len());
        let values = vec![left.env, left.output, right.env, right.output];
        let fork = Fork {
            span,
            mode: self.fork_mode(),
            start,
            len: branches.len(),
            left: left.function,
            right: right.function,
            flags: left.flags() | (right.flags() << 1),
        };
        let id = self
            .global
            .queue_inherited(Work::ParFork(fork), &self.mono_chain);
        Branch {
            function: id,
            env: self.scoped_stack_values(id, values),
            output: self.instruction(Instruction::StackSretBuf(8)),
            sret: 0,
        }
    }

    pub(super) fn lower_fork(&mut self, fork: Fork) -> Register {
        let env = self.instruction(Instruction::Environment);
        let mut offset = 0;
        let mut next = |builder: &mut Self| {
            let key = builder.integer(&offset.to_string());
            offset += 1;
            builder.runtime(RuntimeOp::Load, vec![env, key])
        };
        let l_env = next(self);
        let l_out = next(self);
        let r_env = next(self);
        let r_out = next(self);
        let left = self.instruction(Instruction::FunctionAddress(fork.left));
        let right = self.instruction(Instruction::FunctionAddress(fork.right));
        let flags = self.instruction(Instruction::RawU64(fork.flags));
        self.runtime(
            RuntimeOp::ParJoin,
            vec![left, l_env, l_out, right, r_env, r_out, flags],
        )
    }

    fn run_branches(&mut self, branches: &[Branch], span: Span) -> Vec<Register> {
        match branches {
            [] => return Vec::new(),
            [one] => {
                let value = self.invoke(
                    Target::FunctionWithEnv {
                        function: one.function,
                        environment: one.env,
                    },
                    vec![one.output],
                    false,
                );
                return vec![value];
            }
            _ => {}
        }
        let (l, r) = branches.split_at(branches.len() / 2);
        let left = self.subtree(l, span, 0);
        let right = self.subtree(r, span, l.len());
        let l_fn = self.instruction(Instruction::FunctionAddress(left.function));
        let r_fn = self.instruction(Instruction::FunctionAddress(right.function));
        let flags = self.instruction(Instruction::RawU64(left.flags() | (right.flags() << 1)));
        self.runtime(
            RuntimeOp::ParJoin,
            vec![
                l_fn,
                left.env,
                left.output,
                r_fn,
                right.env,
                right.output,
                flags,
            ],
        );
        // The unwind edge skips all reads. On success every slot is initialized.
        branches
            .iter()
            .map(|branch| self.runtime(RuntimeOp::OutBufRead, vec![branch.output]))
            .collect()
    }

    pub(super) fn lower_par_join(&mut self, input: TirExprId, span: Span) -> Result<Register> {
        let plan = self
            .global
            .typed
            .effects
            .joins
            .get(&span)
            .ok_or_else(|| self.unsupported(span, "unresolved parallel join shape"))?;
        let output = self
            .global
            .typed
            .types
            .get(&span)
            .map(|ty| self.concrete(ty))
            .ok_or_else(|| self.unsupported(span, "unresolved parallel join result"))?;
        let mut labels = match &plan.shape {
            JoinShape::Record(names) => names.clone(),
            _ => Vec::new(),
        };
        let mut branches = Vec::new();
        if plan.literal.is_some() {
            let node = self.tir().expr(self.peel_transparent(input));
            let items: Vec<_> = match &node.kind {
                TirExpr::Tuple(items) | TirExpr::Array(items) => items.clone(),
                TirExpr::Record { fields, .. } => fields.iter().map(|f| f.value).collect(),
                _ if plan.shape == JoinShape::Unit => Vec::new(),
                _ => return Err(self.unsupported(span, "parallel join literal")),
            };
            for (index, &expr) in items.iter().enumerate() {
                let ty = result_slot(&output, &labels, index)
                    .ok_or_else(|| self.unsupported(span, "parallel join branch result"))?;
                let branch = self.prepare_branch(expr, ty, index, None)?;
                branches.push(branch);
            }
            for item in items {
                self.disarm_consumed_expr(item);
            }
            if !labels.is_empty() {
                let mut pairs: Vec<_> = labels.into_iter().zip(branches).collect();
                pairs.sort_by(|(a, _), (b, _)| a.cmp(b));
                (labels, branches) = pairs.into_iter().unzip();
            }
        } else {
            let collection = self.expr(input)?;
            self.disarm_consumed_expr(input);
            let count = match output.base_ty() {
                Ty::Tuple(items) => items.len(),
                Ty::Record(fields, _) => fields.len(),
                Ty::Array(_) => plan
                    .origins
                    .as_ref()
                    .map(Vec::len)
                    .ok_or_else(|| self.unsupported(span, "dynamic parallel array worker"))?,
                Ty::Unit => 0,
                _ => return Err(self.unsupported(span, "stored parallel join shape")),
            };
            for index in 0..count {
                let closure = if matches!(plan.shape, JoinShape::Record(_)) {
                    let key = self.instruction(Instruction::RawU64(index as u64));
                    self.runtime(RuntimeOp::RecordGet, vec![collection, key])
                } else {
                    let key = self.integer(&index.to_string());
                    self.runtime(RuntimeOp::Load, vec![collection, key])
                };
                let ty = result_slot(&output, &labels, index)
                    .ok_or_else(|| self.unsupported(span, "parallel join stored result"))?;
                branches.push(self.prepare_branch(input, ty, index, Some(closure))?);
            }
        }
        // Keep all captured values in live SSA registers while a later
        // initializer might allocate. The GC does not trace unmanaged
        // stack environments. Construct those only after the last factory
        // has returned, with no allocating steps until the fork.
        let branches = branches
            .into_iter()
            .map(|branch| Branch {
                function: branch.function,
                env: self.scoped_stack_values(branch.function, branch.captures),
                output: self.instruction(Instruction::StackSretBuf(8 + branch.sret)),
                sret: branch.sret,
            })
            .collect::<Vec<_>>();
        let values = self.run_branches(&branches, span);
        let arena = self.arena_depth > 0;
        Ok(match output.base_ty() {
            Ty::Unit => self.unit(),
            Ty::Tuple(members) => {
                let types = members
                    .iter()
                    .map(|m| Some(m.ty.clone()))
                    .collect::<Vec<_>>();
                self.build_tuple_in_typed(values, &types, arena)
            }
            Ty::Record(fields, _) => {
                let field_types = fields
                    .iter()
                    .map(|(k, m)| (k.clone(), m.ty.clone()))
                    .collect();
                let floats = self.record_f64_fields(Some(&output));
                let fields = labels.into_iter().zip(values).collect::<BTreeMap<_, _>>();
                self.build_record_in_typed(fields, &floats, Some(&field_types), arena)
            }
            Ty::Array(_) => self.assemble_parallel_array(values, &output, span),
            _ => return Err(self.unsupported(span, "parallel result structure")),
        })
    }

    fn assemble_parallel_array(
        &mut self,
        values: Vec<Register>,
        output: &Ty,
        span: Span,
    ) -> Register {
        let elem = if self.is_f64_array_ty(Some(output)) {
            StackArrayElem::F64
        } else {
            self.raw64_array_elem_ty(Some(output))
                .or_else(|| self.packed_small_int_elem_ty(Some(output)))
                .unwrap_or(StackArrayElem::Value)
        };
        let stack = self.global.stack_arrays.init_len.contains_key(&span);
        let arena = self.arena_depth > 0
            && matches!(output.base_ty(), Ty::Array(element)
            if self.global.typed.is_flat_arena_layout(&element.ty) == Some(true));
        let list = if stack {
            self.instruction(Instruction::StackArrayInit {
                count: values.len(),
                elem,
            })
        } else if elem == StackArrayElem::F64 {
            self.runtime(
                if arena {
                    RuntimeOp::ArenaF64ArrayNew
                } else {
                    RuntimeOp::F64ArrayNew
                },
                Vec::new(),
            )
        } else if let Some(tag) = elem.packed_kind() {
            let kind = self.instruction(Instruction::RawU64(u64::from(tag)));
            self.runtime(
                if arena {
                    RuntimeOp::ArenaRaw64ArrayNew
                } else {
                    RuntimeOp::Raw64ArrayNew
                },
                vec![kind],
            )
        } else {
            self.runtime(
                if arena {
                    RuntimeOp::ArenaArrayNew
                } else {
                    RuntimeOp::ArrayNew
                },
                Vec::new(),
            )
        };
        for (i, value) in values.into_iter().enumerate() {
            let (value, set, push) = match elem {
                StackArrayElem::F64 => (
                    self.instruction(Instruction::UnboxF64(value)),
                    RuntimeOp::F64ArraySetProved,
                    RuntimeOp::F64ArrayPush,
                ),
                StackArrayElem::U64 => (
                    self.instruction(Instruction::UnboxU64(value)),
                    RuntimeOp::Raw64ArraySetProved,
                    RuntimeOp::Raw64ArrayPush,
                ),
                StackArrayElem::I64 => (
                    self.instruction(Instruction::UnboxI64(value)),
                    RuntimeOp::Raw64ArraySetProved,
                    RuntimeOp::Raw64ArrayPush,
                ),
                _ => (value, RuntimeOp::ArraySetProved, RuntimeOp::Append),
            };
            if stack {
                let idx = self.integer(&i.to_string());
                self.runtime(set, vec![list, idx, value]);
            } else {
                self.runtime(push, vec![list, value]);
            }
        }
        list
    }
}
