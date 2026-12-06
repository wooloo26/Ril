use std::collections::{BTreeMap, BTreeSet};

use lang_sema::{
    hir::DefinitionId,
    syntax::{Expr, ExprId, StmtKind},
    ty::Value,
};

use super::{Builder, Result, Work};
use crate::{FunctionId, Instruction, Register, Target};

impl Builder<'_, '_> {
    pub(super) fn named_captures(&self, id: DefinitionId) -> Vec<DefinitionId> {
        let hir = &self.global.typed.hir;
        let def = hir.definition(id);
        let Some(root_stmt) = def.stmt else {
            return Vec::new();
        };
        let root_file = def.name.span.file;
        let root_ast = &hir.file(root_file).ast;
        let root_fn_span = root_ast.stmt(root_stmt).span;
        let mut captures = BTreeSet::new();
        let mut visited_fns = BTreeSet::new();
        let mut work = vec![id];
        while let Some(cur_id) = work.pop() {
            if !visited_fns.insert(cur_id) {
                continue;
            }
            let cur_def = hir.definition(cur_id);
            let Some(stmt_id) = cur_def.stmt else {
                continue;
            };
            let cur_file = cur_def.name.span.file;
            if cur_file != root_file {
                continue;
            }
            let ast = &hir.file(cur_file).ast;
            let cur_stmt_span = ast.stmt(stmt_id).span;
            let StmtKind::Function(fun) = &ast.stmt(stmt_id).value.kind else {
                continue;
            };
            let mut spans = Vec::new();
            if let Some(body_id) = fun.body {
                spans.push(ast.expr(body_id).span);
            }
            for &h in &fun.helpers {
                spans.push(ast.stmt(h).span);
            }
            for span in spans {
                for (_, ref_def_id) in hir.references_within(span) {
                    if self
                        .global
                        .typed
                        .staging
                        .meta_parameters
                        .contains(&ref_def_id)
                    {
                        continue;
                    }
                    let ref_def = hir.definition(ref_def_id);
                    let rspan = ref_def.name.span;
                    match ref_def.kind {
                        lang_sema::hir::DefinitionKind::Local => {
                            let inside_cur = rspan.file == cur_file
                                && rspan.start >= cur_stmt_span.start
                                && rspan.end <= cur_stmt_span.end;
                            let inside_root = rspan.file == root_file
                                && rspan.start >= root_fn_span.start
                                && rspan.end <= root_fn_span.end;
                            if !inside_cur && !inside_root && rspan.file == root_file {
                                captures.insert(ref_def_id);
                            }
                        }
                        lang_sema::hir::DefinitionKind::Function => {
                            // Only traverse nested/sibling local functions in the same file.
                            if let Some(target_stmt) = ref_def.stmt
                                && rspan.file == root_file
                                && !ast.items.contains(&target_stmt)
                            {
                                work.push(ref_def_id);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        captures.into_iter().collect()
    }

    pub(super) fn environment(&mut self, captures: &[DefinitionId]) -> Register {
        if captures.is_empty() {
            return self.unit();
        }
        let environment = self.runtime("lrt_tuple", Vec::new());
        for id in captures {
            if let Some(&value) = self.locals.get(id) {
                self.runtime("lrt_append", vec![environment, value]);
            }
        }
        environment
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
        self.runtime("lrt_closure", vec![address, arity, environment])
    }

    pub(super) fn invoke_closure(&mut self, closure: Register, args: Vec<Register>) -> Register {
        let arity = self.instruction(Instruction::RawU64(
            u64::try_from(args.len()).unwrap_or(u64::MAX),
        ));
        let address = self.runtime("lrt_closure_address", vec![closure, arity]);
        let environment = self.runtime("lrt_closure_environment", vec![closure]);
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
        spans: impl IntoIterator<Item = lang_source::span::Span>,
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
                if matches!(info.kind, lang_sema::hir::DefinitionKind::Function) {
                    for up_def in self.named_captures(def) {
                        referenced.push(up_def);
                    }
                }
            }
        }
        capture.into_iter().collect()
    }

    pub(super) fn lift(
        &mut self,
        id: ExprId,
        arguments: Option<&BTreeMap<DefinitionId, Value>>,
    ) -> Result<Register> {
        self.lift_with_tail_resume(id, arguments, None)
    }

    pub(super) fn lift_with_tail_resume(
        &mut self,
        id: ExprId,
        arguments: Option<&BTreeMap<DefinitionId, Value>>,
        tail_resume_k: Option<DefinitionId>,
    ) -> Result<Register> {
        let span = self.ast().expr(id).span;
        let capture = self.collect_captures_in_spans(std::iter::once(span));
        let environment = self.environment(&capture);
        let mut statics = self.statics.clone();
        if let Some(arguments) = arguments {
            statics.extend(arguments.clone());
        }
        let work = Work::Closure {
            file: self.file,
            syntax: id,
            captures: capture,
            types: self.types.clone(),
            statics,
            tail_resume_k,
        };
        let function = self.global.queue(work);
        let arity = match &self.ast().expr(id).value {
            Expr::Closure { params, .. } => params.iter().filter(|param| !param.is_meta).count(),
            Expr::Accessor(_) => 1,
            _ => 0,
        };
        Ok(self.box_closure(function, arity, environment))
    }
}
