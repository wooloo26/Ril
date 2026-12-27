use std::collections::HashMap;

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{self, Expr, ExprId, Member, Pattern, StmtKind, Type, TypeDefinition};
use num_traits::ToPrimitive;

use crate::{
    ProofAstArg, Ty, Value,
    check::{Checker, Env},
    forms::partition_type_fn_params,
    solver::{Atom, KeyConst, PathStep, Place},
};

use super::{CallerArgRef, ProofArgVal, ast_arg_to_proof_val};

impl Checker<'_> {
    pub(crate) fn extract_static_proof_angle_args(
        &self,
        file: FileId,
        tf_id: DefinitionId,
        angle_args: &[syntax::GenericArg],
    ) -> Option<Vec<Option<ProofAstArg>>> {
        let def = self.hir.definition(tf_id);
        let stmt = def.stmt?;
        let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind else {
            return None;
        };
        if let TypeDefinition::Data(ty_id) = &decl.definition
            && decl.kind == syntax::TypeKind::Alias
            && self.hir.is_refinement_alias_ty(def.name.span.file, *ty_id)
        {
            return Some(Vec::new());
        }
        let (TypeDefinition::Function(tf_params, _)
        | TypeDefinition::BuiltinFunction(tf_params, _)) = &decl.definition
        else {
            return None;
        };
        let (type_params, Some(_), trailing) = partition_type_fn_params(tf_params) else {
            return None;
        };
        let extra_type_count = angle_args
            .len()
            .saturating_sub(trailing.len())
            .min(type_params.len());
        let mut bound: Vec<Option<ProofAstArg>> = vec![None; trailing.len() + extra_type_count];
        for (idx, slot) in bound.iter_mut().enumerate() {
            if idx >= trailing.len() {
                if let Some(syntax::GenericArg::Type(ty_id)) = angle_args.get(idx) {
                    *slot = Some(ProofAstArg::Type(file, *ty_id));
                }
                continue;
            }
            match angle_args.get(idx) {
                Some(
                    syntax::GenericArg::Value(expr)
                    | syntax::GenericArg::Angled { quote: expr, .. },
                ) => {
                    *slot = Some(ProofAstArg::Expr(*expr));
                }
                Some(syntax::GenericArg::Type(ty_id)) => {
                    if let Type::Range {
                        start,
                        end,
                        inclusive,
                    } = self.ast(file).ty(*ty_id).value
                    {
                        *slot = Some(ProofAstArg::Range {
                            lo: start,
                            hi: end,
                            inclusive,
                        });
                    } else if let Some((cid, _)) = self.constant_in_type_arg(file, *ty_id) {
                        *slot = Some(ProofAstArg::ConstDef(cid));
                    } else if let Some((sub_id, _)) =
                        self.unapplied_type_fn_in_type_arg(file, *ty_id)
                    {
                        *slot = Some(ProofAstArg::TypeFnRef(sub_id));
                    }
                }
                _ => {}
            }
        }
        Some(bound)
    }

    /// Extract `(tf_id, extra_args_by_trailing_param_idx)` from a static proof guard AST node.
    pub(crate) fn extract_static_proof_guard(
        &self,
        guard: &syntax::Path,
    ) -> Option<(DefinitionId, Vec<Option<ProofAstArg>>)> {
        let tf_id = self.hir.resolve_static_proof_guard(guard)?;
        let angle_args = guard
            .segments
            .last()
            .map(|s| s.arguments.as_slice())
            .unwrap_or(&[]);
        let bound = self.extract_static_proof_angle_args(guard.span.file, tf_id, angle_args)?;
        Some((tf_id, bound))
    }

    /// Extract `(tf_id, all_value_args)` from a standalone `where` static proof `Proof<arg0, arg1, ...>`.
    pub(crate) fn extract_where_proof(
        &self,
        path: &syntax::Path,
    ) -> Option<(DefinitionId, Vec<Option<ProofAstArg>>)> {
        let tf_id = self.hir.resolve_static_proof_guard(path)?;
        let def = self.hir.definition(tf_id);
        let stmt = def.stmt?;
        let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind else {
            return None;
        };
        let file = path.span.file;
        if let TypeDefinition::Data(ty_id) = &decl.definition
            && decl.kind == syntax::TypeKind::Alias
            && self.hir.is_refinement_alias_ty(def.name.span.file, *ty_id)
        {
            let angle_args = path
                .segments
                .last()
                .map(|s| s.arguments.as_slice())
                .unwrap_or(&[]);
            let arg0 = match angle_args.first() {
                Some(
                    syntax::GenericArg::Value(expr)
                    | syntax::GenericArg::Angled { quote: expr, .. },
                ) => Some(ProofAstArg::Expr(*expr)),
                Some(syntax::GenericArg::Type(ty_id)) => self
                    .constant_in_type_arg(file, *ty_id)
                    .map(|(cid, _)| ProofAstArg::ConstDef(cid)),
                _ => None,
            };
            return Some((tf_id, vec![arg0]));
        }
        let (TypeDefinition::Function(tf_params, _)
        | TypeDefinition::BuiltinFunction(tf_params, _)) = &decl.definition
        else {
            return None;
        };
        let (type_params, Some(_), trailing) = partition_type_fn_params(tf_params) else {
            return None;
        };
        let angle_args = path
            .segments
            .last()
            .map(|s| s.arguments.as_slice())
            .unwrap_or(&[]);
        let val_count = 1 + trailing.len();
        let extra_type_count = angle_args
            .len()
            .saturating_sub(val_count)
            .min(type_params.len());
        let mut bound: Vec<Option<ProofAstArg>> = vec![None; val_count + extra_type_count];
        for (idx, slot) in bound.iter_mut().enumerate() {
            if idx >= val_count {
                if let Some(syntax::GenericArg::Type(ty_id)) = angle_args.get(idx) {
                    *slot = Some(ProofAstArg::Type(file, *ty_id));
                }
                continue;
            }
            match angle_args.get(idx) {
                Some(
                    syntax::GenericArg::Value(expr)
                    | syntax::GenericArg::Angled { quote: expr, .. },
                ) => {
                    *slot = Some(ProofAstArg::Expr(*expr));
                }
                Some(syntax::GenericArg::Type(ty_id)) => {
                    if let Type::Range {
                        start,
                        end,
                        inclusive,
                    } = self.ast(file).ty(*ty_id).value
                    {
                        *slot = Some(ProofAstArg::Range {
                            lo: start,
                            hi: end,
                            inclusive,
                        });
                    } else if let Some((cid, _)) = self.constant_in_type_arg(file, *ty_id) {
                        *slot = Some(ProofAstArg::ConstDef(cid));
                    } else if let Some((sub_id, _)) =
                        self.unapplied_type_fn_in_type_arg(file, *ty_id)
                    {
                        *slot = Some(ProofAstArg::TypeFnRef(sub_id));
                    }
                }
                _ => {}
            }
        }
        Some((tf_id, bound))
    }

    pub(super) fn where_proofs_of(
        &self,
        sig: &syntax::Signature,
        is_exit: bool,
    ) -> Vec<(DefinitionId, Vec<Option<ProofAstArg>>, Span)> {
        let mut out = Vec::new();
        for wp in &sig.where_proofs {
            let pred = match &wp.kind {
                syntax::WhereProofKind::Entry(pred) if !is_exit => pred,
                syntax::WhereProofKind::Exit(pred) if is_exit => pred,
                _ => continue,
            };
            if let syntax::RefinementPred::Named(path) = pred
                && let Some((tf_id, args)) = self.extract_where_proof(path)
            {
                out.push((tf_id, args, wp.span));
            }
        }
        out
    }

    pub(crate) fn where_proofs_rank_measures(
        &self,
        proofs: &[syntax::WhereProof],
    ) -> Vec<(Vec<ExprId>, Span)> {
        let mut out = Vec::new();
        for wp in proofs {
            if let syntax::WhereProofKind::Recur(measures) = &wp.kind
                && !measures.is_empty()
            {
                out.push((measures.clone(), wp.span));
            }
        }
        out
    }

    pub(super) fn where_expr_proofs_of(
        &self,
        sig: &syntax::Signature,
        is_exit: bool,
    ) -> Vec<(ExprId, Span)> {
        let mut out = Vec::new();
        for wp in &sig.where_proofs {
            let pred = match &wp.kind {
                syntax::WhereProofKind::Entry(pred) if !is_exit => pred,
                syntax::WhereProofKind::Exit(pred) if is_exit => pred,
                _ => continue,
            };
            if let syntax::RefinementPred::Expr(expr) = pred {
                out.push((*expr, wp.span));
            }
        }
        out
    }

    // -------------------------------------------------------------------------
    // 3. Callee Entry Seeding & Default Verification
    // -------------------------------------------------------------------------

    pub(crate) fn param_static_proofs(
        &self,
        file: FileId,
        param: &syntax::Parameter,
    ) -> Vec<(DefinitionId, Vec<Option<ProofAstArg>>, Span)> {
        let mut out = Vec::new();
        let skip = if param.ty.is_some() {
            self.count_leading_type_pipe_guards(&param.guards)
        } else {
            0
        };
        for guard in param.guards.get(skip..).unwrap_or(&[]) {
            if let Some((tf_id, extra)) = self.extract_static_proof_guard(guard)
                && !self.is_type_transformer_readonly(tf_id)
                && !self.is_type_guard_readonly(tf_id)
            {
                out.push((tf_id, extra, guard.span));
            }
        }
        if let Some(ty_id) = param.ty
            && let Type::Refined(_, preds) = &self.ast(file).ty(ty_id).value
        {
            for pred in preds {
                if let syntax::RefinementPred::Named(guard) = pred
                    && let Some((tf_id, extra)) = self.extract_static_proof_guard(guard)
                {
                    if self.is_type_transformer_readonly(tf_id) {
                        out.clear();
                    } else if !self.is_type_guard_readonly(tf_id) {
                        out.push((tf_id, extra, guard.span));
                    }
                }
            }
        }
        out
    }

    pub(super) fn return_static_proofs(
        &self,
        file: FileId,
        sig: &syntax::Signature,
    ) -> Vec<(DefinitionId, Vec<Option<ProofAstArg>>, Span)> {
        let mut out = Vec::new();
        let skip = if sig.result.is_some() {
            self.count_leading_type_pipe_guards(&sig.guards)
        } else {
            0
        };
        for guard in sig.guards.get(skip..).unwrap_or(&[]) {
            if let Some((tf_id, extra)) = self.extract_static_proof_guard(guard)
                && !self.is_type_transformer_readonly(tf_id)
                && !self.is_type_guard_readonly(tf_id)
            {
                out.push((tf_id, extra, guard.span));
            }
        }
        if let Some(res_ty) = sig.result
            && let syntax::Type::Refined(_, preds) = &self.ast(file).ty(res_ty).value
        {
            for pred in preds {
                if let syntax::RefinementPred::Named(guard) = pred
                    && let Some((tf_id, extra)) = self.extract_static_proof_guard(guard)
                {
                    if self.is_type_transformer_readonly(tf_id) {
                        out.clear();
                    } else if !self.is_type_guard_readonly(tf_id) {
                        out.push((tf_id, extra, guard.span));
                    }
                }
            }
        }
        out
    }

    pub(crate) fn seed_fn_param_proofs(&mut self, env: &mut Env, fun: &syntax::Function) {
        for p in &fun.signature.params {
            if p.is_meta {
                continue;
            }
            let Some(name) = &p.name else { continue };
            let Some(param_id) = self.resolve(name.span) else {
                continue;
            };
            if let Some(param_ty) = self.bindings.get(&param_id).cloned() {
                let param_place = Place::local(param_id);
                self.seed_ty_refinements(env, &param_place, &param_ty);
            }
            for (tf_id, extra, _) in self.param_static_proofs(env.ctx.file, p) {
                let mut arg_vals = Vec::with_capacity(1 + extra.len());
                arg_vals.push(ProofArgVal::Place(Place::local(param_id)));
                for opt in extra {
                    arg_vals.push(ast_arg_to_proof_val(opt));
                }
                let mut scratch = env.flow.refinements.dbm.clone();
                if let Ok(Some(pred)) =
                    self.lower_and_instantiate_proof(env, &mut scratch, tf_id, &arg_vals)
                {
                    scratch.assume(&pred);
                    scratch.forget_temps();
                    env.flow.refinements.dbm = scratch;
                }
            }
        }
        for (tf_id, args, _) in self.where_proofs_of(&fun.signature, false) {
            let arg_vals: Vec<ProofArgVal> = args.into_iter().map(ast_arg_to_proof_val).collect();
            let mut scratch = env.flow.refinements.dbm.clone();
            if let Ok(Some(pred)) =
                self.lower_and_instantiate_proof(env, &mut scratch, tf_id, &arg_vals)
            {
                scratch.assume(&pred);
                scratch.forget_temps();
                env.flow.refinements.dbm = scratch;
            }
        }
        for (expr, _) in self.where_expr_proofs_of(&fun.signature, false) {
            self.relate_proofs(env, expr, true);
        }
        // Seed call-entry ghost atoms (`EntryVal` / `EntryLen`) for parameters (and any `Pre<p.f...>`
        // sub-places referenced by exit `where` specs) so postconditions can relate exit state to
        // call-entry state at zero runtime cost.
        if !fun.signature.guards.is_empty()
            || fun
                .signature
                .where_proofs
                .iter()
                .any(|wp| matches!(wp.kind, syntax::WhereProofKind::Exit(_)))
            || fun.signature.result.is_some_and(|r| {
                matches!(
                    self.ast(env.ctx.file).ty(r).value,
                    lang_syntax::syntax::Type::Refined(..)
                )
            })
        {
            for param in &fun.signature.params {
                if param.is_meta {
                    continue;
                }
                if let Some(name) = &param.name
                    && let Some(pid) = self.resolve(name.span)
                {
                    let place = Place::local(pid);
                    env.flow.refinements.dbm.add_eq(
                        Atom::EntryVal(place.clone()),
                        Atom::Val(place.clone()),
                        0,
                    );
                    env.flow.refinements.dbm.add_eq(
                        Atom::EntryLen(place.clone()),
                        Atom::Len(place),
                        0,
                    );
                }
            }
            let mut sub_places = Vec::new();
            for wp in &fun.signature.where_proofs {
                if let syntax::WhereProofKind::Exit(syntax::RefinementPred::Expr(expr)) = &wp.kind {
                    self.collect_pre_places_in_expr(env, *expr, &mut sub_places);
                }
            }
            for place in sub_places {
                if !place.path.is_empty() {
                    env.flow.refinements.dbm.add_eq(
                        Atom::EntryVal(place.clone()),
                        Atom::Val(place.clone()),
                        0,
                    );
                    env.flow.refinements.dbm.add_eq(
                        Atom::EntryLen(place.clone()),
                        Atom::Len(place),
                        0,
                    );
                }
            }
        }
    }

    fn collect_pre_places_in_expr(&self, env: &Env, expr: ExprId, out: &mut Vec<Place>) {
        let ast = self.ast(env.ctx.file);
        if let Some((_, Intrinsic::Pre, val_args)) = self.erased_type_fn_call(env.ctx.file, expr)
            && let [arg] = val_args.as_slice()
            && let Some(p) = self.resolve_place(env, *arg)
            && !out.contains(&p)
        {
            out.push(p);
        }
        match &ast.expr(expr).value {
            Expr::Binary { left, right, .. } => {
                self.collect_pre_places_in_expr(env, *left, out);
                self.collect_pre_places_in_expr(env, *right, out);
            }
            Expr::Unary { value, .. } | Expr::Raw { base: value, .. } => {
                self.collect_pre_places_in_expr(env, *value, out);
            }
            Expr::Call { callee, args } => {
                self.collect_pre_places_in_expr(env, *callee, out);
                for a in args {
                    self.collect_pre_places_in_expr(env, a.value, out);
                }
            }
            Expr::Path(path) => {
                for seg in &path.segments {
                    for arg in &seg.arguments {
                        if let syntax::GenericArg::Value(e)
                        | syntax::GenericArg::Angled { quote: e, .. } = arg
                        {
                            self.collect_pre_places_in_expr(env, *e, out);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    pub(crate) fn verify_binding_proofs(
        &mut self,
        env: &mut Env,
        guards: &[syntax::Path],
        value_expr: ExprId,
    ) {
        if env.flags.shadow {
            return;
        }
        let val_span = self.ast(env.ctx.file).expr(value_expr).span;
        for guard in guards {
            let Some((tf_id, extra)) = self.extract_static_proof_guard(guard) else {
                continue;
            };
            let mut arg_vals = Vec::with_capacity(1 + extra.len());
            arg_vals.push(ProofArgVal::Expr(value_expr));
            for opt in extra {
                arg_vals.push(ast_arg_to_proof_val(opt));
            }
            self.verify_proof_obligation(
                env,
                tf_id,
                &arg_vals,
                val_span,
                guard.span,
                "binding value does not satisfy static proof",
            );
        }
    }

    pub(crate) fn seed_binding_guard_proofs(
        &mut self,
        env: &mut Env,
        pattern: syntax::PatternId,
        guards: &[syntax::Path],
    ) {
        let Pattern::Binding(_, name) = &self.ast(env.ctx.file).pattern(pattern).value else {
            return;
        };
        let Some(local_id) = self.resolve(name.span) else {
            return;
        };
        for guard in guards {
            let Some((tf_id, extra)) = self.extract_static_proof_guard(guard) else {
                continue;
            };
            let mut arg_vals = Vec::with_capacity(1 + extra.len());
            arg_vals.push(ProofArgVal::Place(Place::local(local_id)));
            for opt in extra {
                arg_vals.push(ast_arg_to_proof_val(opt));
            }
            let mut scratch = env.flow.refinements.dbm.clone();
            if let Ok(Some(pred)) =
                self.lower_and_instantiate_proof(env, &mut scratch, tf_id, &arg_vals)
            {
                scratch.assume(&pred);
                scratch.forget_temps();
                env.flow.refinements.dbm = scratch;
            }
        }
    }

    pub(crate) fn check_default_param_proofs(
        &mut self,
        env: &mut Env,
        fun: &syntax::Function,
        param_idx: usize,
        default_expr: ExprId,
    ) {
        let Some(p) = fun.signature.params.get(param_idx) else {
            return;
        };
        if p.is_meta || env.flags.shadow {
            return;
        }
        let default_span = self.ast(env.ctx.file).expr(default_expr).span;
        for (tf_id, extra, guard_span) in self.param_static_proofs(env.ctx.file, p) {
            let mut arg_vals = Vec::with_capacity(1 + extra.len());
            arg_vals.push(ProofArgVal::Expr(default_expr));
            for opt in extra {
                arg_vals.push(ast_arg_to_proof_val(opt));
            }
            self.verify_proof_obligation(
                env,
                tf_id,
                &arg_vals,
                default_span,
                guard_span,
                "default argument does not satisfy static proof",
            );
        }
    }

    // -------------------------------------------------------------------------
    // 4. Callee Exit Return Proof Verification (with active `defer` invalidation!)
    // -------------------------------------------------------------------------

    pub(crate) fn eval_callee_guard_arg(
        &self,
        env: &Env,
        def_file: FileId,
        guard_arg: ProofAstArg,
        formal_to_caller: &HashMap<DefinitionId, ExprId>,
    ) -> Option<ProofArgVal> {
        self.eval_guard_arg(
            def_file,
            guard_arg,
            GuardArgMap::Caller {
                env,
                map: formal_to_caller,
            },
        )
    }

    pub(crate) fn eval_mapped_guard_arg(
        &self,
        def_file: FileId,
        guard_arg: ProofAstArg,
        formal_to_local: &HashMap<DefinitionId, DefinitionId>,
    ) -> Option<ProofArgVal> {
        self.eval_guard_arg(def_file, guard_arg, GuardArgMap::Local(formal_to_local))
    }

    fn eval_guard_arg(
        &self,
        def_file: FileId,
        guard_arg: ProofAstArg,
        mapping: GuardArgMap<'_>,
    ) -> Option<ProofArgVal> {
        let guard_arg = match guard_arg {
            ProofAstArg::ConstDef(id) => {
                return self
                    .static_constant_value(id)
                    .and_then(value_to_proof_arg_val);
            }
            ProofAstArg::TypeFnRef(id) => return Some(ProofArgVal::TypeFnRef(id)),
            ProofAstArg::Type(tfile, ty_id) => return Some(ProofArgVal::AstType(tfile, ty_id)),
            ProofAstArg::Range { lo, hi, inclusive } => {
                let is_float = lo.into_iter().chain(hi).any(|b| {
                    self.types
                        .get(&self.ast(def_file).expr(b).span)
                        .is_some_and(|t| matches!(t.erased_base(), Ty::F32 | Ty::F64))
                });
                let lo_val = match lo {
                    Some(e) => Some(Box::new(self.eval_guard_arg(
                        def_file,
                        ProofAstArg::Expr(e),
                        mapping,
                    )?)),
                    None => None,
                };
                let hi_val = match hi {
                    Some(e) => Some(Box::new(self.eval_guard_arg(
                        def_file,
                        ProofAstArg::Expr(e),
                        mapping,
                    )?)),
                    None => None,
                };
                return Some(ProofArgVal::Range {
                    lo: lo_val,
                    hi: hi_val,
                    inclusive,
                    is_float,
                });
            }
            ProofAstArg::Expr(e) => e,
        };
        let ast = self.ast(def_file);
        if let Some(val) = self.staging.static_values.get(&ast.expr(guard_arg).span) {
            return value_to_proof_arg_val(val);
        }
        match &ast.expr(guard_arg).value {
            Expr::Closure { .. } => Some(ProofArgVal::Closure(def_file, guard_arg)),
            Expr::Range {
                start,
                end,
                inclusive,
            } => {
                let is_float = (*start).into_iter().chain(*end).any(|b| {
                    self.types
                        .get(&ast.expr(b).span)
                        .is_some_and(|t| matches!(t.erased_base(), Ty::F32 | Ty::F64))
                });
                let lo = match start {
                    Some(e) => Some(Box::new(self.eval_guard_arg(
                        def_file,
                        ProofAstArg::Expr(*e),
                        mapping,
                    )?)),
                    None => None,
                };
                let hi = match end {
                    Some(e) => Some(Box::new(self.eval_guard_arg(
                        def_file,
                        ProofAstArg::Expr(*e),
                        mapping,
                    )?)),
                    None => None,
                };
                Some(ProofArgVal::Range {
                    lo,
                    hi,
                    inclusive: *inclusive,
                    is_float,
                })
            }
            Expr::Literal(lit) => value_to_proof_arg_val(&crate::literal(lit).ok()?),
            Expr::Unit => Some(ProofArgVal::KeyConst(KeyConst::Unit)),
            Expr::Path(path) => {
                if let Some((_, Intrinsic::ProofLen, val_args)) =
                    self.erased_type_fn_call(def_file, guard_arg)
                    && let [inner_expr] = val_args.as_slice()
                {
                    let inner =
                        self.eval_guard_arg(def_file, ProofAstArg::Expr(*inner_expr), mapping)?;
                    return match (inner, mapping) {
                        (ProofArgVal::Expr(caller_expr), GuardArgMap::Caller { env, .. }) => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let a = scratch.fresh_temp();
                            self.constrain_len_expr(env.dbm_ctx(), &mut scratch, &a, caller_expr);
                            if let Some(c) = scratch.exact(&a) {
                                Some(ProofArgVal::Const(c))
                            } else {
                                self.resolve_place(env, caller_expr)
                                    .map(|p| ProofArgVal::Atom(Atom::Len(p)))
                            }
                        }
                        (ProofArgVal::Place(p), GuardArgMap::Caller { env, .. }) => {
                            let len_atom = Atom::Len(p);
                            if let Some(c) = env.flow.refinements.dbm.exact(&len_atom) {
                                Some(ProofArgVal::Const(c))
                            } else {
                                Some(ProofArgVal::Atom(len_atom))
                            }
                        }
                        (ProofArgVal::Place(p), GuardArgMap::Local(_)) => {
                            Some(ProofArgVal::Atom(Atom::Len(p)))
                        }
                        _ => None,
                    };
                }
                let id = self.resolve(path.span)?;
                match mapping {
                    GuardArgMap::Caller { map, .. } => {
                        if let Some(&caller_expr) = map.get(&id) {
                            return Some(ProofArgVal::Expr(caller_expr));
                        }
                        if let Some(val) = self.static_constant_value(id) {
                            return value_to_proof_arg_val(val);
                        }
                        if self.hir.definition(id).kind == lang_hir::DefinitionKind::Local {
                            return Some(ProofArgVal::Place(Place::local(id)));
                        }
                        None
                    }
                    GuardArgMap::Local(map) => {
                        if let Some(&local_id) = map.get(&id) {
                            return Some(ProofArgVal::Place(Place::local(local_id)));
                        }
                        value_to_proof_arg_val(self.static_constant_value(id)?)
                    }
                }
            }
            Expr::Member {
                base,
                member,
                safe: false,
            } => {
                let base_val = self.eval_guard_arg(def_file, ProofAstArg::Expr(*base), mapping)?;
                let seg = match member {
                    Member::Name(n) => PathStep::field(&n.value),
                    Member::Index(n) => PathStep::Tuple(n.value.parse().ok()?),
                    Member::Computed(_) => return None,
                };
                match (base_val, mapping) {
                    (ProofArgVal::Place(mut p), _) => {
                        p.path.push(seg);
                        Some(ProofArgVal::Place(p))
                    }
                    (ProofArgVal::Expr(e), GuardArgMap::Caller { env, .. }) => {
                        if let Some(mut p) = self.resolve_place(env, e) {
                            p.path.push(seg);
                            Some(ProofArgVal::Place(p))
                        } else {
                            self.project_expr_path(env, e, &[seg])
                                .map(ProofArgVal::Expr)
                        }
                    }
                    _ => None,
                }
            }
            Expr::Unary { op, value } if op.value == "-" => {
                let inner = self.eval_guard_arg(def_file, ProofAstArg::Expr(*value), mapping)?;
                match inner {
                    ProofArgVal::Const(c) => Some(ProofArgVal::Const(c.checked_neg()?)),
                    ProofArgVal::KeyConst(KeyConst::F32(bits)) => Some(ProofArgVal::KeyConst(
                        KeyConst::F32((-f32::from_bits(bits)).to_bits()),
                    )),
                    ProofArgVal::KeyConst(KeyConst::F64(bits)) => Some(ProofArgVal::KeyConst(
                        KeyConst::F64((-f64::from_bits(bits)).to_bits()),
                    )),
                    _ => None,
                }
            }
            Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-") => {
                let l = self.eval_guard_arg(def_file, ProofAstArg::Expr(*left), mapping)?;
                let r = self.eval_guard_arg(def_file, ProofAstArg::Expr(*right), mapping)?;
                let to_const = |v: &ProofArgVal| -> Option<i128> {
                    match (v, mapping) {
                        (ProofArgVal::Const(c), _) => Some(*c),
                        (ProofArgVal::Atom(a), GuardArgMap::Caller { env, .. }) => {
                            env.flow.refinements.dbm.exact(a)
                        }
                        (ProofArgVal::Place(p), GuardArgMap::Caller { env, .. }) => {
                            env.flow.refinements.dbm.exact(&Atom::Val(p.clone()))
                        }
                        (ProofArgVal::Expr(e), GuardArgMap::Caller { env, .. }) => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let a = self.expr_to_atom(env.dbm_ctx(), &mut scratch, *e);
                            scratch.exact(&a)
                        }
                        _ => None,
                    }
                };
                let lc = to_const(&l)?;
                let rc = to_const(&r)?;
                match op.value.as_str() {
                    "+" => lc.checked_add(rc).map(ProofArgVal::Const),
                    "-" => lc.checked_sub(rc).map(ProofArgVal::Const),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn resolve_callee_guard_arg_for_return(
        &self,
        env: &mut Env,
        def_file: FileId,
        guard_arg: ExprId,
        formal_to_caller: &HashMap<DefinitionId, ExprId>,
    ) -> Option<CallerArgRef> {
        let ast = self.ast(def_file);
        match &ast.expr(guard_arg).value {
            Expr::Literal(lit) => match crate::literal(lit).ok()? {
                Value::Int(n) => Some(CallerArgRef::Const(n.to_i128()?)),
                Value::Str(s) => Some(CallerArgRef::KeyConst(KeyConst::str(&s))),
                Value::Bool(b) => Some(CallerArgRef::KeyConst(KeyConst::Bool(b))),
                Value::Bytes(b) => Some(CallerArgRef::KeyConst(KeyConst::Bytes(b))),
                _ => None,
            },
            Expr::Unit => Some(CallerArgRef::KeyConst(KeyConst::Unit)),
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                if let Some(&caller_expr) = formal_to_caller.get(&id) {
                    if let Some(p) = self.resolve_place(env, caller_expr) {
                        return Some(CallerArgRef::Place(p));
                    }
                    if let Expr::Raw { base, safe: false } =
                        &self.ast(env.ctx.file).expr(caller_expr).value
                        && let Some(p) = self.resolve_place(env, *base)
                    {
                        return Some(CallerArgRef::Place(p));
                    }
                    if let Expr::Call { callee, args } =
                        &self.ast(env.ctx.file).expr(caller_expr).value
                        && let Expr::Path(cpath) = &self.ast(env.ctx.file).expr(*callee).value
                        && let Some(cid) = self.resolve(cpath.span)
                        && self.hir.intrinsic(cid) == Some(Intrinsic::Clone)
                        && let [carg] = args.as_slice()
                        && let Some(p) = self.resolve_place(env, carg.value)
                    {
                        return Some(CallerArgRef::Place(p));
                    }
                    if let Some(c) = self.const_int(env, caller_expr) {
                        return Some(CallerArgRef::Const(c));
                    }
                    if self.is_int_expr(env, caller_expr) {
                        let (dctx, dbm) = env.split_dbm();
                        let t = dbm.fresh_temp();
                        self.constrain_expr(dctx, dbm, &t, caller_expr);
                        return Some(CallerArgRef::Atom(t));
                    }
                    let (dctx, dbm) = env.split_dbm();
                    let key_atom = self.key_expr_to_atom(dctx, dbm, caller_expr);
                    if let Some(a) = key_atom {
                        return Some(CallerArgRef::Atom(a));
                    }
                    let expr_span = self.ast(env.ctx.file).expr(caller_expr).span;
                    let is_len_bearing = self.types.get(&expr_span).is_some_and(|t| {
                        let base = self.normalize(t).erased_base();
                        matches!(base, Ty::Str | Ty::Bytes | Ty::Array(_) | Ty::Map(..))
                            || base.as_set(self.hir).is_some()
                    });
                    if is_len_bearing {
                        let (dctx, dbm) = env.split_dbm();
                        let snap = dbm.fresh_call_snap();
                        self.constrain_len_expr(dctx, dbm, &snap, caller_expr);
                        return Some(CallerArgRef::LenAtom(snap));
                    }
                } else if let Some(val) = self.static_constant_value(id) {
                    return match val {
                        Value::Int(n) => Some(CallerArgRef::Const(n.to_i128()?)),
                        Value::Str(s) => Some(CallerArgRef::KeyConst(KeyConst::str(s))),
                        Value::Bool(b) => Some(CallerArgRef::KeyConst(KeyConst::Bool(*b))),
                        Value::Bytes(b) => Some(CallerArgRef::KeyConst(KeyConst::Bytes(b.clone()))),
                        Value::Unit => Some(CallerArgRef::KeyConst(KeyConst::Unit)),
                        _ => None,
                    };
                } else if self.hir.definition(id).kind == lang_hir::DefinitionKind::Local {
                    return Some(CallerArgRef::Place(Place::local(id)));
                }
                None
            }
            Expr::Member {
                base,
                member,
                safe: false,
            } => {
                let base_ref = self.resolve_callee_guard_arg_for_return(
                    env,
                    def_file,
                    *base,
                    formal_to_caller,
                )?;
                let seg = match member {
                    Member::Name(n) => PathStep::field(&n.value),
                    Member::Index(n) => PathStep::Tuple(n.value.parse().ok()?),
                    Member::Computed(_) => return None,
                };
                match base_ref {
                    CallerArgRef::Place(mut p) => {
                        p.path.push(seg);
                        Some(CallerArgRef::Place(p))
                    }
                    _ => None,
                }
            }
            Expr::Unary { op, value } if op.value == "-" => {
                let CallerArgRef::Const(c) = self.resolve_callee_guard_arg_for_return(
                    env,
                    def_file,
                    *value,
                    formal_to_caller,
                )?
                else {
                    return None;
                };
                Some(CallerArgRef::Const(c.checked_neg()?))
            }
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
enum GuardArgMap<'a> {
    Caller {
        env: &'a Env,
        map: &'a HashMap<DefinitionId, ExprId>,
    },
    Local(&'a HashMap<DefinitionId, DefinitionId>),
}

fn value_to_proof_arg_val(val: &Value) -> Option<ProofArgVal> {
    match val {
        Value::Int(n) => Some(ProofArgVal::Const(n.to_i128()?)),
        Value::F32(bits) => Some(ProofArgVal::KeyConst(KeyConst::F32(*bits))),
        Value::F64(bits) => Some(ProofArgVal::KeyConst(KeyConst::F64(*bits))),
        Value::Str(s) => Some(ProofArgVal::KeyConst(KeyConst::str(s))),
        Value::Bool(b) => Some(ProofArgVal::KeyConst(KeyConst::Bool(*b))),
        Value::Bytes(b) => Some(ProofArgVal::KeyConst(KeyConst::Bytes(b.clone()))),
        Value::Unit => Some(ProofArgVal::KeyConst(KeyConst::Unit)),
        _ => None,
    }
}
