use std::collections::BTreeMap;

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::span::Span;
use lang_syntax::syntax::{Argument, Expr, ExprId};
use lang_ty::Value;

use super::{Builder, Result};
use crate::{DraftOp, FloatUnaryOp, Instruction, Register, Target, Terminator};

impl Builder<'_, '_> {
    pub(super) fn primitive(
        &mut self,
        id: DefinitionId,
        name: &str,
        args: &[Argument],
        span: Span,
    ) -> Result<Register> {
        let intrinsic = self.global.typed.hir.intrinsic(id);
        if intrinsic == Some(Intrinsic::RecoverPanic)
            && let [action] = args
        {
            return self.absorb(action.value, span);
        }
        if intrinsic == Some(Intrinsic::MetaDispatch)
            && let [value_arg, handler_arg] = args
        {
            return self.lower_meta_dispatch(value_arg.value, handler_arg.value, span);
        }
        if intrinsic == Some(Intrinsic::Derive)
            && let [base, update] = args
        {
            let base = self.expr(base.value)?;
            let draft = self.draft(DraftOp::Begin, vec![base]);
            let abort = self.block(0);
            let done = self.block(1);
            self.traps.push((self.scopes.len(), abort));
            let callback = self.expr(update.value)?;
            self.invoke_closure(callback, vec![draft]);
            self.traps.pop();
            let result = self.draft(DraftOp::Commit, vec![draft]);
            self.terminate(Terminator::Jump(done, vec![result]));
            self.current = Some(abort);
            let outer_unwind = self.unwind_pad();
            self.term_at(
                abort,
                Terminator::Invoke {
                    target: Target::Draft(DraftOp::Abort),
                    arguments: vec![draft],
                    normal: outer_unwind,
                    unwind: outer_unwind,
                    cleanup: true,
                    keep_result: false,
                },
            );
            self.current = Some(done);
            return Ok(self.result_param(done));
        }
        if intrinsic == Some(Intrinsic::StringRepr)
            && let [argument] = args
        {
            let argument_span = self.ast().expr(argument.value).span;
            let value = self.expr(argument.value)?;
            if let Some(plan) = self
                .global
                .typed
                .inspection_plan(span, argument_span, &self.types)
            {
                let plan = self.constant(&plan, span)?;
                return Ok(self.runtime("lrt_inspect_typed", vec![value, plan]));
            }
            return Ok(self.runtime("lrt_inspect", vec![value]));
        }
        if intrinsic == Some(Intrinsic::Len)
            && let [argument] = args
        {
            let value = self.collection(argument.value)?;
            return Ok(self.runtime("lrt_len", vec![value]));
        }
        let values = if let Some(decl) = self.global.declaration(id) {
            self.arguments(
                &decl.signature.params,
                decl.name.span.file,
                args,
                &BTreeMap::new(),
                span,
            )?
        } else {
            args.iter()
                .map(|arg| self.expr(arg.value))
                .collect::<Result<Vec<_>>>()?
        };
        let Some(symbol) = self.global.typed.hir.runtime_symbol(id) else {
            return Err(self.unsupported(span, &format!("primitive {name}")));
        };
        match (symbol, values.as_slice()) {
            ("lrt_math_sqrt", [x]) => {
                let raw = self.instruction(Instruction::UnboxF64(*x));
                let res = self.instruction(Instruction::FloatUnaryOp {
                    op: FloatUnaryOp::Sqrt,
                    value: raw,
                });
                return Ok(self.instruction(Instruction::BoxF64(res)));
            }
            ("lrt_math_floor", [x]) => {
                let raw = self.instruction(Instruction::UnboxF64(*x));
                let res = self.instruction(Instruction::FloatUnaryOp {
                    op: FloatUnaryOp::Floor,
                    value: raw,
                });
                return Ok(self.instruction(Instruction::BoxF64(res)));
            }
            ("lrt_math_ceil", [x]) => {
                let raw = self.instruction(Instruction::UnboxF64(*x));
                let res = self.instruction(Instruction::FloatUnaryOp {
                    op: FloatUnaryOp::Ceil,
                    value: raw,
                });
                return Ok(self.instruction(Instruction::BoxF64(res)));
            }
            ("lrt_math_trunc", [x]) => {
                let raw = self.instruction(Instruction::UnboxF64(*x));
                let res = self.instruction(Instruction::FloatUnaryOp {
                    op: FloatUnaryOp::Trunc,
                    value: raw,
                });
                return Ok(self.instruction(Instruction::BoxF64(res)));
            }
            ("lrt_to_f64", [x]) => {
                let res = self.instruction(Instruction::IntToF64(*x));
                return Ok(self.instruction(Instruction::BoxF64(res)));
            }
            ("lrt_append", [arr, item])
                if args
                    .first()
                    .is_some_and(|a| self.is_f64_array_expr(a.value)) =>
            {
                let raw = self.instruction(Instruction::UnboxF64(*item));
                return Ok(self.runtime("lrt_f64_array_push", vec![*arr, raw]));
            }
            _ => {}
        }
        Ok(self.runtime(symbol, values))
    }

    fn absorb(&mut self, action: ExprId, span: Span) -> Result<Register> {
        let action = self.expr(action)?;
        let caught = self.block(0);
        let join = self.block(1);
        self.traps.push((self.scopes.len(), caught));
        let result = self.invoke_closure(action, Vec::new());
        self.traps.pop();
        let ok = self.tag("Ok", vec![result]);
        self.terminate(Terminator::Jump(join, vec![ok]));
        self.current = Some(caught);
        let message = self.runtime("lrt_panic_take", Vec::new());
        let info = self.tag("Panicked", vec![message]);
        let error = self.tag("Err", vec![info]);
        self.terminate(Terminator::Jump(join, vec![error]));
        self.current = Some(join);
        self.params(join)
            .first()
            .copied()
            .ok_or_else(|| self.unsupported(span, "panic boundary result"))
    }

    fn lower_meta_dispatch(
        &mut self,
        subject_expr: ExprId,
        handler_expr: ExprId,
        span: Span,
    ) -> Result<Register> {
        let (params, body) = match &self.ast().expr(handler_expr).value {
            Expr::Closure { params, body, .. } => (params.clone(), *body),
            _ => return Err(self.unsupported(span, "Meta::dispatch requires an inline closure")),
        };
        let [case_param, payload_param] = params.as_slice() else {
            return Err(self.unsupported(span, "Meta::dispatch handler arity"));
        };
        let subject = self.expr(subject_expr)?;
        let cases = self
            .global
            .typed
            .eval_sum_dispatch_cases(span, &self.statics, &self.types)?;
        if cases.is_empty() {
            let msg = self.string("empty sum dispatch");
            let _ = self.runtime("lrt_panic", vec![msg]);
            self.terminate(Terminator::Unreachable);
            return Ok(self.unit());
        }
        let saved = self.locals.clone();
        let names: Vec<_> = saved.keys().copied().collect();
        let scopes = self.scopes.clone();
        let end = self.block(names.len() + 1);
        let old_inline_return = self
            .inline_return
            .replace((end, scopes.len(), names.clone()));
        let mut active = false;
        let total = cases.len();
        for (idx, (tag, arity)) in cases.into_iter().enumerate() {
            let is_last = idx + 1 == total;
            let next_case = if is_last {
                None
            } else {
                let hit = self.block(0);
                let miss = self.block(names.len());
                let cond = self.is_tag(subject, &tag, arity == 0);
                let miss_args: Vec<_> = names
                    .iter()
                    .filter_map(|id| self.locals.get(id).copied())
                    .collect();
                let miss_jump = self.block(0);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes: hit,
                    no: miss_jump,
                });
                self.current = Some(miss_jump);
                self.terminate(Terminator::Jump(miss, miss_args));
                self.current = Some(hit);
                Some(miss)
            };

            let overlay = self.global.typed.specialize_sum_dispatch_case(
                span,
                &tag,
                arity,
                &self.statics,
                &self.types,
            )?;
            let old_statics = self.statics.clone();
            self.statics.extend(overlay.bound_statics.clone());
            self.overlays.push(overlay);

            let case_val = Value::Record(BTreeMap::from([
                ("arity".into(), Value::Int(arity.into())),
                ("tag".into(), Value::Str(tag)),
            ]));
            let case_reg = self.constant(&case_val, span)?;
            let payload_reg = if arity == 0 {
                self.unit()
            } else if arity == 1 {
                let key = self.integer("0");
                self.runtime("lrt_load", vec![subject, key])
            } else {
                let tuple = self.runtime("lrt_tuple", Vec::new());
                for index in 0..arity {
                    let key = self.integer(&index.to_string());
                    let elem = self.runtime("lrt_load", vec![subject, key]);
                    self.runtime("lrt_append", vec![tuple, elem]);
                }
                tuple
            };

            let arm_res = (|| -> Result<()> {
                if let Some(pat) = case_param.pattern {
                    self.bind(pat, case_reg)?;
                } else if let Some(name) = &case_param.name {
                    self.bind_name(name, case_reg);
                }
                if let Some(pat) = payload_param.pattern {
                    self.bind(pat, payload_reg)?;
                } else if let Some(name) = &payload_param.name {
                    self.bind_name(name, payload_reg);
                }
                let result = self.expr(body)?;
                active |= self.current.is_some();
                if self.current.is_some() {
                    self.join_with(end, &names, result);
                }
                Ok(())
            })();

            self.overlays.pop();
            self.statics = old_statics;
            arm_res?;

            if let Some(miss) = next_case {
                self.locals.clear();
                for (id, param) in names.iter().copied().zip(self.params(miss)) {
                    self.locals.insert(id, param);
                }
                self.scopes.clone_from(&scopes);
                self.current = Some(miss);
            }
        }
        self.inline_return = old_inline_return;
        let has_end_jump = active
            || self
                .function
                .blocks
                .iter()
                .any(|b| matches!(b.terminator, Some(Terminator::Jump(t, _)) if t == end));
        if has_end_jump {
            self.current = Some(end);
            self.locals.clear();
            for (id, param) in names.iter().copied().zip(self.params(end)) {
                self.locals.insert(id, param);
            }
            self.scopes = scopes;
            Ok(self.result_param(end))
        } else {
            self.current = None;
            Ok(self.unit())
        }
    }
}
