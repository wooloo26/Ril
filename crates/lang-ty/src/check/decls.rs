use std::{
    collections::{BTreeMap, HashMap, HashSet},
    sync::Arc,
};

use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Function, Mode, StmtId, StmtKind, TypeDefinition};

use super::{Checker, Env, Phase, any_ty, substitute, transform, unknown_callable};
use crate::{AdtKind, BoundExpr, Callable, GenericValue, Ty, TypeRefinement, Value};

impl Checker<'_> {
    pub(crate) fn declare_function(&mut self, id: DefinitionId) -> Arc<Callable> {
        if let Some(value) = self.callables.get(&id) {
            return Arc::clone(value);
        }
        let def = self.hir.definition(id);
        let Some(stmt) = def.stmt else {
            return Arc::new(unknown_callable());
        };
        let file = def.name.span.file;
        let ast = self.ast(file);
        let StmtKind::Function(function) = &ast.stmt(stmt).value.kind else {
            return Arc::new(unknown_callable());
        };
        if !self.guards.resolving.insert(id) {
            return Arc::new(unknown_callable());
        }
        let mut env = Env::new(file, def.scope);
        if function.is_meta {
            env.ctx.phase = Phase::MetaValue;
        }
        if let Some(parameter) = function
            .generics
            .iter()
            .find(|param| param.default.is_some())
        {
            self.error(
                Code::E0316,
                parameter.name.span,
                "function generic parameters cannot have defaults",
            );
        }
        self.generic_env(&mut env, &function.generics);
        let mut call_val = self.callable(&mut env, &function.signature, true);
        for parameter in &function.generics {
            if crate::forms::is_value_generic_param(parameter)
                && let Some(id) = self.resolve(parameter.name.span)
            {
                // Explicit static parameters are bound by specialization.
                // Implicit array indices remain erased.
                self.staging.meta_parameters.insert(id);
            }
        }
        call_val.is_with = function.is_with;
        let is_eff_op = self.hir.operation_effect(id).is_some();
        // Inherit `@no(...)` contracts monotonically from file-level `@no(...)` headers and
        // enclosing `sub Name @no(...)` scopes for runtime functions (skipping `meta fn` and `eff` ops).
        if !function.is_meta && !is_eff_op {
            let file_id = def.name.span.file;
            let file_scope = self.hir.module_scope(file_id);
            let file_forbids: Vec<_> = self
                .ast(file_id)
                .items
                .iter()
                .filter_map(|&sid| match &self.ast(file_id).stmt(sid).value.kind {
                    StmtKind::ModuleForbids(forbids) if !forbids.is_empty() => {
                        Some(forbids.clone())
                    }
                    _ => None,
                })
                .collect();
            for forbids in file_forbids {
                let mut mod_env = Env::new(file_id, file_scope);
                let (frow, fbs, fall) =
                    self.expand_effect_paths(&mut mod_env, &forbids, true, true);
                if fall.is_some() {
                    call_val.forbid_all_effects = true;
                }
                for (b, _) in fbs {
                    if !call_val.forbid_behaviors.contains(&b) {
                        call_val.forbid_behaviors.push(b);
                    }
                }
                for eff in frow.concrete {
                    if !call_val.forbid_effects.contains(&eff) {
                        call_val.forbid_effects.push(eff);
                    }
                }
            }
            let sub_chain = self.hir.enclosing_sub_stmts(def.scope);
            for (sub_scope, sub_file, sub_stmt) in sub_chain {
                let sub_forbids: Vec<_> = match &self.ast(sub_file).stmt(sub_stmt).value.kind {
                    StmtKind::Sub { items, .. } => items
                        .iter()
                        .filter_map(|&sid| match &self.ast(sub_file).stmt(sid).value.kind {
                            StmtKind::ModuleForbids(forbids) if !forbids.is_empty() => {
                                Some(forbids.clone())
                            }
                            _ => None,
                        })
                        .collect(),
                    _ => continue,
                };
                for forbids in sub_forbids {
                    let mut sub_env = Env::new(sub_file, sub_scope);
                    let (frow, fbs, fall) =
                        self.expand_effect_paths(&mut sub_env, &forbids, true, true);
                    if fall.is_some() {
                        call_val.forbid_all_effects = true;
                    }
                    for (b, _) in fbs {
                        if !call_val.forbid_behaviors.contains(&b) {
                            call_val.forbid_behaviors.push(b);
                        }
                    }
                    for eff in frow.concrete {
                        if !call_val.forbid_effects.contains(&eff) {
                            call_val.forbid_effects.push(eff);
                        }
                    }
                }
            }
            call_val.forbid_effects.sort();
            call_val.forbid_effects.dedup();
            call_val.forbid_behaviors.sort();
            call_val.forbid_behaviors.dedup();
        }
        // Check contradictions between declared positive effects/explicit behaviors and `@no(...)`.
        if call_val.forbid_all_effects {
            if !call_val.effects.is_empty()
                || !call_val.effect_vars.is_empty()
                || !call_val.explicit_behaviors.is_empty()
            {
                self.error(
                    Code::E0628,
                    function.name.span,
                    "conflicting '@no(all)' with declared effect or behavior",
                );
            }
        } else {
            for eff in &call_val.effects {
                let conflicts = call_val.forbid_effects.iter().any(|forbid| {
                    self.effect_covers(forbid, eff) || self.effect_covers(eff, forbid)
                });
                if conflicts {
                    self.error(
                        Code::E0628,
                        function.name.span,
                        format!("conflicting effect '@{eff}' with '@no(...)' contract"),
                    );
                }
            }
            for &b in &call_val.explicit_behaviors {
                if call_val.forbids_behavior(b) {
                    self.error(
                        Code::E0628,
                        function.name.span,
                        format!(
                            "conflicting explicit '@{}' with '@no({})'",
                            b.as_str(),
                            b.as_str()
                        ),
                    );
                }
            }
        }
        // If `main` used an effect alias, ensure all expanded concrete effects are allowed on `main`.
        if function.name.value == "main"
            && self.hir.file(file).kind == lang_syntax::parser::FileKind::Executable
        {
            for eff in &call_val.effects {
                let is_io = eff == "io";
                let is_allowed_async = self.hir.target.allows_async_entry()
                    && self
                        .effect_definition(eff)
                        .is_some_and(|d| self.hir.is_ffi_async_effect(d));
                if !is_io && !is_allowed_async {
                    self.error(
                        Code::E0612,
                        function.name.span,
                        "unhandled user-defined effect on executable entry point",
                    );
                }
            }
        }
        if is_eff_op
            && (!call_val.effects.is_empty()
                || !call_val.effect_vars.is_empty()
                || !call_val.explicit_behaviors.is_empty())
        {
            self.error(
                Code::E0620,
                function.name.span,
                "effect operations cannot declare positive effects or explicit behaviors (only '@ctl' and '@no(...)' are allowed)",
            );
        }
        let call = Arc::new(call_val);
        {
            let has_shared_param = call.parameters.iter().any(|p| p.mode == Mode::Shared);
            let has_mut_param = call.parameters.iter().any(|p| p.mode == Mode::Mut);
            let has_ref_param = call.parameters.iter().any(|p| p.mode == Mode::Ref);
            let mut env_bindings = function
                .signature
                .obligations
                .state
                .iter()
                .filter(|c| c.kind == lang_syntax::syntax::StateKind::Environment)
                .flat_map(|c| &c.bindings);
            let has_shared_up = env_bindings.clone().any(|(st, _)| st.mode == Mode::Shared);
            let has_mut_or_var_up = env_bindings
                .clone()
                .any(|(st, _)| st.mode == Mode::Mut || st.variable);
            let has_ref_up = env_bindings.clone().any(|(st, _)| st.mode == Mode::Ref);
            let has_bare_up = env_bindings.any(|(st, _)| st.mode == Mode::Plain && !st.variable);
            let has_root_via = call.parameters.iter().any(|p| p.mode == Mode::Via);
            let sig_required = if has_shared_param || has_shared_up {
                Mode::Shared
            } else if has_mut_param || has_mut_or_var_up {
                Mode::Mut
            } else if has_ref_param || has_ref_up {
                Mode::Ref
            } else {
                Mode::Plain
            };
            let fn_prefix_fix = |code: Code, target_mode: Mode| -> Option<lang_source::fix::Fix> {
                let stmt_id = self.hir.definition(id).stmt?;
                let hir_file = self.hir.file(file);
                let stmt_start = hir_file.ast.stmt(stmt_id).span.start;
                let name_start = function.name.span.start;
                let header = hir_file.source_text().get(stmt_start..name_start)?;
                let trimmed = header.trim_end();
                let fn_rel = trimmed.strip_suffix("fn")?;
                let fn_end = stmt_start + trimmed.len();
                let mut prefix_start = fn_end - 2;
                if let Some(cur_str) = function.write_mode.as_str() {
                    let before_fn = fn_rel.trim_end();
                    let before_mode = before_fn.strip_suffix(cur_str)?;
                    prefix_start = stmt_start + before_mode.len();
                }
                let replacement = match target_mode.as_str() {
                    Some(m) => format!("{m} fn"),
                    None => "fn".to_owned(),
                };
                let span = Span::new(file, prefix_start, fn_end);
                Some(lang_source::fix::Fix {
                    id: format!("{}:fn_prefix:{}:{}", code.as_str(), span.file.0, span.start),
                    title: format!("Change function prefix to `{replacement}`"),
                    safety: lang_source::fix::FixSafety::Safe,
                    kind: lang_source::fix::FixKind::SignatureSync,
                    is_preferred: true,
                    is_organize_imports: false,
                    edits: vec![lang_source::fix::TextEdit::new(span, replacement)],
                    delta: None,
                })
            };
            let mut emit_prefix_error = |code: Code, msg: &'static str, target_mode: Mode| {
                let target_label = match target_mode.as_str() {
                    Some(m) => format!("{m} fn"),
                    None => "fn".to_owned(),
                };
                let mut diag = lang_source::diag::Diagnostic::error(code, function.name.span, msg)
                    .with_help(format!("change declaration prefix to `{target_label}`"));
                if let Some(fix) = fn_prefix_fix(code, target_mode) {
                    diag = diag.with_fix(fix);
                }
                self.diagnostics.push(diag);
            };
            match (sig_required, function.write_mode) {
                (Mode::Shared, Mode::Shared)
                | (Mode::Mut, Mode::Mut)
                | (Mode::Ref, Mode::Ref)
                | (Mode::Plain, Mode::Plain) => {}
                (Mode::Shared, _) => {
                    emit_prefix_error(
                        Code::E0510,
                        "function takes '^mut' parameter or '&up(^mut ...)' capture and requires '^mut fn'",
                        Mode::Shared,
                    );
                }
                (Mode::Mut, Mode::Plain | Mode::Ref) => {
                    emit_prefix_error(
                        Code::E0510,
                        "function takes 'mut' parameter or '&up(mut/var ...)' capture and requires 'mut fn'",
                        Mode::Mut,
                    );
                }
                (Mode::Mut, Mode::Shared) => {
                    emit_prefix_error(
                        Code::E0529,
                        "excessive '^mut fn' prefix; use 'mut fn'",
                        Mode::Mut,
                    );
                }
                (Mode::Ref, Mode::Plain) => {
                    emit_prefix_error(
                        Code::E0510,
                        "function takes 'ref' parameter or '&up(ref ...)' / '&up(var)' read capture and requires 'ref fn'",
                        Mode::Ref,
                    );
                }
                (Mode::Ref, Mode::Shared) => {
                    emit_prefix_error(
                        Code::E0529,
                        "excessive '^mut fn' prefix; use 'ref fn'",
                        Mode::Ref,
                    );
                }
                (Mode::Ref, Mode::Mut) if !has_root_via => {
                    emit_prefix_error(
                        Code::E0529,
                        "excessive 'mut fn' prefix; use 'ref fn'",
                        Mode::Ref,
                    );
                }
                (Mode::Plain, Mode::Shared) => {
                    emit_prefix_error(
                        Code::E0529,
                        "excessive '^mut fn' prefix on function without '^mut' parameter or '&up(^mut ...)' capture",
                        Mode::Plain,
                    );
                }
                (Mode::Plain, Mode::Mut) if !has_root_via => {
                    emit_prefix_error(
                        Code::E0529,
                        "excessive 'mut fn' prefix on function without 'mut' parameter, '&up(mut/var ...)' capture, or mutating 'via' parameter",
                        Mode::Plain,
                    );
                }
                (Mode::Plain, Mode::Ref) if !has_bare_up => {
                    emit_prefix_error(
                        Code::E0529,
                        "excessive 'ref fn' prefix on function without 'ref' parameter or '&up(ref ...)' / '&up(var)' read capture",
                        Mode::Plain,
                    );
                }
                _ => {}
            }
        }
        if call.open_effects || call.open_state {
            self.error(
                Code::E0547,
                function.name.span,
                "named definitions cannot declare open '@..', '&..', or '@&' on their outer arrow; put them on callback parameters or declare an explicit '<@E>' effect row parameter",
            );
        }
        if self.hir.operation_effect(id).is_some() {
            let is_open_callable =
                |part: &Ty| matches!(part, Ty::Callable(c) if c.open_effects || c.open_state);
            let has_open = call
                .parameters
                .iter()
                .any(|param| any_ty(&param.ty, &mut |p| is_open_callable(p)))
                || any_ty(&call.result, &mut |p| is_open_callable(p));
            if has_open {
                self.error(
                    Code::E0547,
                    function.name.span,
                    "open '@..', '&..', and '@&' are prohibited in effect operation declarations",
                );
            }
            if function.signature.is_ctl {
                for (syntax_param, param) in function.signature.params.iter().zip(&call.parameters)
                {
                    let allow_immutable_linear_ref = param.mode == Mode::Ref
                        && self.is_linear_root_ty(&env, &param.ty)
                        && !self.is_no_borrow_ty(&env, &param.ty)
                        && self.is_non_writable_ty(&env, &param.ty);
                    if matches!(param.mode, Mode::Mut)
                        || (param.mode == Mode::Ref && !allow_immutable_linear_ref)
                    {
                        let span = syntax_param
                            .name
                            .as_ref()
                            .map_or(function.name.span, |n| n.span);
                        self.error(
                            Code::E0401,
                            span,
                            "ctl effect operation forbids call-scoped mut parameters and ref on non-value-linear types",
                        );
                    }
                }
                if matches!(function.signature.result_mode, Mode::Ref | Mode::Shared) {
                    self.error(
                        Code::E0546,
                        function.name.span,
                        "ctl effect operation forbids ref(...)/^mut(...) root returns",
                    );
                }
            }
        }
        if self.exposes_type(&Ty::Callable(Arc::clone(&call)), |id| {
            let def = self.hir.definition(id);
            def.name.span.file == file
                && def
                    .stmt
                    .is_some_and(|stmt| function.helpers.contains(&stmt))
        }) {
            self.error(
                Code::E0315,
                function.name.span,
                "local type escapes in the callable signature",
            );
        }
        self.callables.insert(id, Arc::clone(&call));
        self.bindings.insert(id, Ty::Callable(Arc::clone(&call)));
        self.guards.resolving.remove(&id);
        call
    }

    pub(crate) fn function(&mut self, env: &Env, fun: &Function) {
        let Some(id) = self.resolve(fun.name.span) else {
            return;
        };
        if !self.guards.mark_checked(id) {
            return;
        }
        if let Some(clause) = fun
            .signature
            .obligations
            .state
            .iter()
            .find(|c| c.kind == syntax::StateKind::NoUp)
            && !self.is_zero_capture_fn(id)
        {
            self.error(
                Code::E0534,
                clause.span,
                "'&no(up)' function cannot capture outer local bindings",
            );
        }
        let mut local = env.clone();
        // Helpers can run after a write to any captured live binding.
        // Reopen the flow first, since forgetting skips an unsatisfiable DBM.
        local.flow.refinements.dbm.unsat = false;
        if !self.locals.live.is_empty() {
            local
                .flow
                .refinements
                .options
                .retain(|p, _| !self.locals.live.contains(&p.root));
            local.flow.refinements.dbm.forget_matching(|a| match a {
                crate::solver::Atom::Val(p) => self.locals.live.contains(&p.root),
                crate::solver::Atom::Len(p) => {
                    if !self.locals.live.contains(&p.root) {
                        return false;
                    }
                    // Preserve immutable length facts of fixed-size `Sys::Buffer<T>` and
                    // unaliased read-only `ref` parameters across `where` helper scopes.
                    if p.path.is_empty() {
                        let is_sys_buf = self.bindings.get(&p.root).is_some_and(|ty| {
                            matches!(
                                self.normalize(ty).erased_base(),
                                Ty::Adt(adt) if self.hir.is_sys_buffer(adt.definition)
                            )
                        });
                        let is_unaliased_ref = self.locals.unaliased_ref_params.contains(&p.root)
                            && self.locals.shared_live.is_empty();
                        if (is_sys_buf || is_unaliased_ref)
                            && self.hir.definition(p.root).stmt.is_none()
                        {
                            return false;
                        }
                    }
                    true
                }
                _ => false,
            });
            local.flow.refinements.call_proofs.clear();
        }
        for (_, path) in fun
            .signature
            .obligations
            .state
            .iter()
            .filter(|clause| clause.kind == lang_syntax::syntax::StateKind::Environment)
            .flat_map(|clause| &clause.bindings)
        {
            if let Some(cap_id) = self.resolve(path.span)
                && let Some((_, draft_ty)) = env
                    .fn_ctx
                    .draft_params
                    .iter()
                    .rev()
                    .find(|(id, _)| *id == cap_id)
            {
                let norm = self.normalize(draft_ty);
                if matches!(&norm, Ty::Adt(adt) if self.has_type_invariants(adt.definition))
                    || norm.is_sigma_record()
                {
                    self.error(
                        Code::E0536,
                        path.span,
                        "cannot capture a draft of a type with a static invariant via '&up(...)'",
                    );
                }
            }
        }
        local.ctx.phase = if fun.is_meta {
            Phase::MetaValue
        } else {
            Phase::Runtime
        };
        if !fun.is_meta
            && (!fun.generics.is_empty() || fun.signature.params.iter().any(|param| param.is_meta))
        {
            local.frame.staging_owner = Some(fun.name.span);
        }
        self.generic_env(&mut local, &fun.generics);
        let call = self.declare_function(id);
        local.flags.mode_scope = Some(call.has_via_inputs() || env.flags.mode_scope == Some(true));
        let span = fun.name.span;
        if fun.is_meta {
            if call.result.contains_type_fn() {
                self.error(
                    Code::E0810,
                    span,
                    "type function type 'type fn(...) -> ...' is only valid in the static type layer",
                );
            }
            if call.result.contains_type_value() {
                self.error(Code::E0816, span, "meta fn cannot return a type value");
            }
            if !self.meta_exportable(&local, &call.result, &mut HashSet::new(), true) {
                self.error(
                    Code::E0816,
                    span,
                    "meta fn cannot export a callable or resource",
                );
            }
            if call.open_effects
                || call.open_state
                || !call.effects.is_empty()
                || !call.effect_vars.is_empty()
                || !call.state.is_empty()
            {
                self.error(Code::E0813, span, "meta fn must be pure");
            }
        } else if call.result.contains_type_fn() {
            self.error(
                Code::E0810,
                span,
                "type function type 'type fn(...) -> ...' is only valid in the static type layer",
            );
        } else if call.result.contains_fragment() {
            self.error(
                Code::E0816,
                span,
                "runtime callable cannot return a code fragment",
            );
        } else if call.result.contains_type_value() {
            self.error(
                Code::E0816,
                span,
                "runtime callable cannot return type values",
            );
        }
        local.fn_ctx_mut().closure_result_bindings.clear();
        local.fn_ctx_mut().expected_return = Some(call.result.clone());
        local.fn_ctx_mut().inferred_return = None;
        local.fn_ctx_mut().current_mut_params.clear();
        local.fn_ctx_mut().current_ref_params.clear();
        local.fn_ctx_mut().via_param_defs.clear();
        local.fn_ctx_mut().remaining_with_effects.clear();
        local.fn_ctx_mut().remaining_with_effect_vars.clear();
        let prev_local_escapes = if let Some(body) = fun.body {
            let prev_captured = std::mem::take(&mut self.locals.captured_locals);
            let prev_shared_escaped = std::mem::take(&mut self.locals.shared_escaped_locals);
            self.collect_captured_locals(local.ctx.file, body, &fun.helpers);
            Some((prev_captured, prev_shared_escaped))
        } else {
            None
        };
        for (index, (p, ty)) in fun
            .signature
            .params
            .iter()
            .zip(&call.parameters)
            .enumerate()
        {
            if let Some(name) = &p.name {
                self.define_name(name, ty.ty.clone());
                if p.is_meta || (fun.is_meta && p.mode == Mode::Plain) {
                    self.declare_meta_key(&mut local, p);
                }
                let param_norm = self.normalize(&ty.ty);
                if matches!(param_norm.base_ty(), Ty::Callable(cb) if !cb.has_shared_param())
                    && let Some(param_id) = self.resolve(name.span)
                {
                    self.locals.formal_callback_params.insert(param_id);
                }
                let live_callable = self.carries_live_callable_ty(&local, &param_norm);
                if (p.mode != Mode::Plain
                    || param_norm.contains_live_member_schema()
                    || live_callable)
                    && let Some(param_id) = self.resolve(name.span)
                {
                    self.locals.live.insert(param_id);
                    if p.mode != Mode::Plain || live_callable {
                        self.locals.live_mode_defs.insert(param_id);
                    }
                    if p.mode == Mode::Shared
                        || self.locals.shared_escaped_locals.contains(&param_id)
                    {
                        self.locals.shared_live.insert(param_id);
                    } else if matches!(p.mode, Mode::Mut | Mode::New) {
                        self.locals.exclusive_mut_locals.insert(param_id);
                        if !self.locals.captured_locals.contains(&param_id) {
                            local.fn_ctx_mut().current_mut_params.insert(param_id);
                        }
                    } else if p.mode == Mode::Ref
                        && !self.locals.captured_locals.contains(&param_id)
                    {
                        self.locals.unaliased_ref_params.insert(param_id);
                        local.fn_ctx_mut().current_ref_params.insert(param_id);
                    } else if p.mode == Mode::Via
                        && !self.locals.captured_locals.contains(&param_id)
                    {
                        local.fn_ctx_mut().via_param_defs.insert(param_id);
                    }
                }
            }
            if let Some(default) = p.default {
                let span = self.ast(local.ctx.file).expr(default).span;
                let referenced: HashSet<_> =
                    self.hir.references_within(span).map(|(_, id)| id).collect();
                for (position, formal) in fun.signature.params.iter().enumerate() {
                    if let Some(formal_id) = formal
                        .name
                        .as_ref()
                        .and_then(|name| self.resolve(name.span))
                        .filter(|id| referenced.contains(id))
                    {
                        if position >= index {
                            self.error(
                                Code::E0404,
                                span,
                                "default reads its own or a subsequent parameter",
                            );
                        } else if matches!(
                            formal.mode,
                            Mode::Mut | Mode::Shared | Mode::New | Mode::Via
                        ) || (formal.mode == Mode::Ref
                            && !(p.mode == Mode::Ref
                                && matches!(
                                    &self.ast(local.ctx.file).expr(default).value,
                                    syntax::Expr::Path(path)
                                        if self.resolve(path.span) == Some(formal_id)
                                )))
                        {
                            self.error(Code::E0409, span, "default reads live state");
                        }
                    }
                }
                if p.is_meta {
                    let mut meta_env = local.clone();
                    meta_env.ctx.phase = Phase::MetaValue;
                    self.check_pure_default(&meta_env, default, &ty.ty);
                } else {
                    self.check_pure_default(&local, default, &ty.ty);
                }
            }
        }
        for &helper in &fun.helpers {
            let mut helper_env = env.clone();
            self.statement(&mut helper_env, helper, false);
        }
        for (index, p) in fun.signature.params.iter().enumerate() {
            if !p.is_meta
                && let Some(default) = p.default
            {
                self.check_default_param_proofs(&mut local, fun, index, default);
            }
        }
        if !local.flags.shadow && local.ctx.phase == Phase::Runtime {
            let formals = fun
                .signature
                .params
                .iter()
                .enumerate()
                .filter_map(|(index, p)| Some((self.resolve(p.name.as_ref()?.span)?, index)))
                .collect();
            self.proofs
                .execution
                .parameters
                .insert(fun.name.span, formals);
        }
        self.seed_fn_param_proofs(&mut local, fun);
        for (p, ty) in fun.signature.params.iter().zip(&call.parameters) {
            if !p.is_meta
                && let Some(name) = &p.name
                && let Some(param_id) = self.resolve(name.span)
            {
                let local_file = local.ctx.file;
                if let Some(ty_id) = p.ty
                    && let lang_syntax::syntax::Type::Callable(cb_sig) =
                        &self.ast(local_file).ty(ty_id).value
                {
                    local
                        .fn_ctx_mut()
                        .callback_param_sigs
                        .insert(param_id, (local_file, (**cb_sig).clone()));
                }
                local.fn_ctx_mut().param_defs.insert(param_id);
                self.seed_type_invariants(
                    &mut local,
                    &crate::solver::Place::local(param_id),
                    &ty.ty,
                );
                if local.ctx.phase == Phase::Runtime
                    && self.normalize(&ty.ty).erased_base() == Ty::Int
                {
                    let atom = crate::solver::Atom::Val(crate::solver::Place::local(param_id));
                    if let (Some(lo), Some(hi)) = (
                        local.flow.refinements.dbm.lb(&atom),
                        local.flow.refinements.dbm.ub(&atom),
                    ) && lo <= hi
                    {
                        self.proofs.param_int_bounds.insert(param_id, (lo, hi));
                    }
                }
            }
        }
        local.fn_ctx_mut().exit_where_proofs.clear();
        for wp in &fun.signature.where_proofs {
            self.check_where_proof_item(&mut local, wp);
            if let syntax::WhereProofKind::Exit(pred) = &wp.kind {
                match pred {
                    syntax::RefinementPred::Named(path)
                        if self.hir.resolve_static_proof_guard(path).is_some() =>
                    {
                        local.fn_ctx_mut().exit_where_proofs.push(pred.clone());
                    }
                    syntax::RefinementPred::Expr(_) => {
                        local.fn_ctx_mut().exit_where_proofs.push(pred.clone());
                    }
                    _ => {}
                }
            }
        }
        self.validate_implicit_indices(&local, local.ctx.file, &fun.signature);
        self.collect_export_proofs(local.ctx.file, id, fun);
        if let Some(body) = fun.body {
            let infer_mark = self.pending_infer_checks.len();
            if env.fn_ctx.enclosing_fn.is_some() && !self.hir.is_stdlib_file(env.ctx.file) {
                local.fn_ctx_mut().enclosing_target_inactive = self.is_caller_target_inactive(env);
            }
            local.fn_ctx_mut().current_fn = Some(id);
            local.fn_ctx_mut().enclosing_fn = Some(id);
            local.fn_ctx_mut().inline_sct_safe = true;
            local.fn_ctx_mut().return_scope = Some(self.ast(local.ctx.file).expr(body).span);
            let rank_measures = self.where_proofs_rank_measures(&fun.signature.where_proofs);
            if !rank_measures.is_empty() {
                self.proof_scratch.fn_has_rank.insert(id);
                if !local.flags.shadow && !local.flow.refinements.dbm.unsat {
                    let mut entry_dbm = local.flow.refinements.dbm.clone();
                    for (measures, rspan) in &rank_measures {
                        for &m_expr in measures {
                            let atom = self.expr_to_atom(local.dbm_ctx(), &mut entry_dbm, m_expr);
                            if !entry_dbm.entails_le(&crate::solver::Atom::Zero, &atom, 0) {
                                self.proof_scratch.fn_rank_invalid.insert(id);
                                let m_span = self.ast(local.ctx.file).expr(m_expr).span;
                                let mut diag = lang_source::diag::Diagnostic::error(
                                    Code::E0710,
                                    m_span,
                                    "function termination measure must be non-negative on entry",
                                );
                                if !self.hir.is_stdlib_file(rspan.file) && *rspan != m_span {
                                    diag = diag.with_label(
                                        *rspan,
                                        "required by this 'where recur(...)' clause",
                                    );
                                }
                                let goal = crate::solver::ProofPred::diff_le(
                                    Some(crate::solver::Atom::Zero),
                                    Some(atom),
                                    0,
                                );
                                self.attach_proof_failure_notes(
                                    Some(&local.frame),
                                    &mut diag,
                                    &entry_dbm,
                                    &goal,
                                );
                                diag = diag.with_help(
                                    "prove measure >= 0 on entry (e.g. via `|> Nat` or `where (m >= 0)`)",
                                );
                                self.diagnostics.push(diag);
                            }
                        }
                    }
                }
            }
            let result_has_refinement = Self::ty_contains_refinement(&self.normalize(&call.result));
            let is_private_fn = self.hir.definition(id).visibility == syntax::Visibility::Private;
            let recording_private_summary = is_private_fn
                && !fun.is_meta
                && !fun.is_with
                && !local.flags.shadow
                && local.ctx.phase == Phase::Runtime
                && !self.proof_scratch.private_fn_summaries.contains_key(&id);
            if recording_private_summary {
                let norm_res = self.normalize(&call.result).erased_base();
                let ret_is_int = norm_res == Ty::Int;
                let ret_has_len = matches!(
                    norm_res,
                    Ty::Array(_) | Ty::Str | Ty::Bytes | Ty::Map(..)
                ) || norm_res.as_set(self.hir).is_some()
                    || matches!(&norm_res, Ty::Adt(adt) if self.hir.is_sys_buffer(adt.definition));
                let mut scalar_params = Vec::new();
                let mut mut_coll_params = Vec::new();
                let mut_len_safe = !call.open_state
                    && !call.has_live_up()
                    && !call.has_shared_param()
                    && !call.has_open_effect_or_state_param();
                for (p_idx, (p, ty)) in fun
                    .signature
                    .params
                    .iter()
                    .zip(&call.parameters)
                    .enumerate()
                {
                    if p.is_meta {
                        continue;
                    }
                    let Some(name) = &p.name else { continue };
                    let Some(param_id) = self.resolve(name.span) else {
                        continue;
                    };
                    let pbase = self.normalize(&ty.ty).erased_base();
                    if pbase == Ty::Int {
                        if p.mode == Mode::Plain {
                            scalar_params.push((p_idx, param_id, false));
                        }
                    } else if matches!(pbase, Ty::Array(_) | Ty::Str | Ty::Bytes | Ty::Map(..))
                        || pbase.as_set(self.hir).is_some()
                        || matches!(&pbase, Ty::Adt(adt) if self.hir.is_sys_buffer(adt.definition))
                    {
                        if matches!(p.mode, Mode::Plain | Mode::Ref) {
                            scalar_params.push((p_idx, param_id, true));
                        }
                        if mut_len_safe
                            && p.mode == Mode::Mut
                            && local.fn_ctx.current_mut_params.contains(&param_id)
                        {
                            mut_coll_params.push((p_idx, param_id));
                        }
                    }
                }
                let param_offsets = vec![None; scalar_params.len()];
                let mut_len_deltas = vec![None; mut_coll_params.len()];
                self.proof_scratch.active_summary_fns.push(id);
                self.proof_scratch.private_exit_accum.insert(
                    id,
                    crate::check::PrivateExitAccum {
                        saw_normal_exit: false,
                        saw_recursion: false,
                        ret_is_int,
                        ret_has_len,
                        ret_int_bounds: None,
                        ret_len_bounds: None,
                        scalar_params,
                        param_offsets,
                        mut_coll_params,
                        mut_len_deltas,
                    },
                );
            }
            local.flags.checking_fn_tail = !local.fn_ctx.exit_where_proofs.is_empty()
                || result_has_refinement
                || recording_private_summary;
            let prev_with_fn_body = self.with_fn_body_check.take();
            if fun.is_with {
                self.check_with_fn_acyclic(id, fun.name.span);
                local.fn_ctx_mut().remaining_with_effects = call.with_effects.clone();
                local.fn_ctx_mut().remaining_with_effect_vars = call.with_effect_vars.clone();
                self.with_fn_body_check = Some((
                    id,
                    fun.name.span,
                    call.with_effects.clone(),
                    call.with_effect_vars.clone(),
                ));
            }
            self.expect(&mut local, body, &call.result);
            if let Some((_, with_fn_span, decl_effs, decl_vars)) = self.with_fn_body_check.take()
                && !local.flags.shadow
            {
                for eff in &decl_effs {
                    self.error(
                        Code::E0624,
                        with_fn_span,
                        format!(
                            "with fn declares '@with({eff})' but does not install a handler for it"
                        ),
                    );
                }
                for &var in &decl_vars {
                    let vname = &self.hir.definition(var).name.value;
                    self.error(
                        Code::E0624,
                        with_fn_span,
                        format!("with fn declares '@with({vname})' but does not install a handler for it"),
                    );
                }
            }
            self.with_fn_body_check = prev_with_fn_body;
            local.fn_ctx_mut().remaining_with_effects.clear();
            local.fn_ctx_mut().remaining_with_effect_vars.clear();
            local.flags.checking_fn_tail = false;
            if !local.flow.refinements.unpacked.is_empty() && !local.flags.shadow {
                let mut exit_env = local.clone();
                let defers = exit_env.frame.active_defers.clone();
                for defer_expr in defers {
                    self.invalidate_loop_mutations(&mut exit_env, defer_expr);
                }
                self.repack_all_unpacked(
                    &mut exit_env,
                    self.ast(local.ctx.file).expr(body).span,
                    "mutable invariant not restored before function exit",
                );
            }
            if let Some((prev_captured, prev_shared_escaped)) = prev_local_escapes {
                self.locals.captured_locals = prev_captured;
                self.locals.shared_escaped_locals = prev_shared_escaped;
            }
            if recording_private_summary {
                self.proof_scratch.active_summary_fns.pop();
                if let Some(accum) = self.proof_scratch.private_exit_accum.remove(&id)
                    && accum.saw_normal_exit
                    && !accum.saw_recursion
                {
                    let mut summary = crate::check::PrivateFnSummary {
                        ret_int_bounds: accum.ret_int_bounds,
                        ret_len_bounds: accum.ret_len_bounds,
                        ret_param_offsets: Vec::new(),
                        mut_param_len_effects: Vec::new(),
                    };
                    for (&(p_idx, _, param_is_len), offset_opt) in
                        accum.scalar_params.iter().zip(&accum.param_offsets)
                    {
                        if let Some((hi, lo)) = offset_opt
                            && (hi.is_some() || lo.is_some())
                        {
                            summary
                                .ret_param_offsets
                                .push(crate::check::RetParamOffset {
                                    formal_idx: p_idx,
                                    param_is_len,
                                    ret_is_len: accum.ret_has_len && !accum.ret_is_int,
                                    ret_minus_param_ub: *hi,
                                    param_minus_ret_ub: *lo,
                                });
                        }
                    }
                    for (&(p_idx, _), delta_opt) in
                        accum.mut_coll_params.iter().zip(&accum.mut_len_deltas)
                    {
                        if let Some((min_d, max_d)) = delta_opt {
                            match (*min_d, *max_d) {
                                (Some(0), Some(0)) => {
                                    summary
                                        .mut_param_len_effects
                                        .push((p_idx, crate::proofs::PostLenEffect::PreservesLen));
                                }
                                (Some(lo), Some(hi)) if lo == hi => {
                                    summary.mut_param_len_effects.push((
                                        p_idx,
                                        crate::proofs::PostLenEffect::ExactDelta(lo),
                                    ));
                                }
                                (lo, hi) if lo.is_some() || hi.is_some() => {
                                    summary.mut_param_len_effects.push((
                                        p_idx,
                                        crate::proofs::PostLenEffect::BoundedDelta {
                                            min_delta: lo,
                                            max_delta: hi,
                                        },
                                    ));
                                }
                                _ => {}
                            }
                        }
                    }
                    if summary.ret_int_bounds.is_some()
                        || summary.ret_len_bounds.is_some()
                        || !summary.ret_param_offsets.is_empty()
                        || !summary.mut_param_len_effects.is_empty()
                    {
                        // Check if any explicit `where ->` exit postcondition on this private helper
                        // is already directly entailed by the automatic summary.
                        if !fun.signature.where_proofs.is_empty() {
                            let mut sum_dbm = crate::solver::Dbm::new();
                            let ret_atom = sum_dbm.fresh_temp();
                            let ret_len_atom = sum_dbm.fresh_temp();
                            if let Some((lo, hi)) = summary.ret_int_bounds {
                                if let Some(neg) = lo.checked_neg() {
                                    sum_dbm.add_le(
                                        crate::solver::Atom::Zero,
                                        ret_atom.clone(),
                                        neg,
                                    );
                                }
                                sum_dbm.add_le(ret_atom.clone(), crate::solver::Atom::Zero, hi);
                            }
                            if let Some((lo, hi)) = summary.ret_len_bounds {
                                if let Some(neg) = lo.checked_neg() {
                                    sum_dbm.add_le(
                                        crate::solver::Atom::Zero,
                                        ret_len_atom.clone(),
                                        neg,
                                    );
                                }
                                sum_dbm.add_le(ret_len_atom.clone(), crate::solver::Atom::Zero, hi);
                            }
                            for off in &summary.ret_param_offsets {
                                if let Some(p) = fun.signature.params.get(off.formal_idx)
                                    && let Some(pname) = &p.name
                                    && let Some(pid) = self.resolve(pname.span)
                                {
                                    let pa = if off.param_is_len {
                                        crate::solver::Atom::Len(crate::solver::Place::local(pid))
                                    } else {
                                        crate::solver::Atom::Val(crate::solver::Place::local(pid))
                                    };
                                    let sa = if off.ret_is_len {
                                        ret_len_atom.clone()
                                    } else {
                                        ret_atom.clone()
                                    };
                                    if let Some(hi) = off.ret_minus_param_ub {
                                        sum_dbm.add_le(sa.clone(), pa.clone(), hi);
                                    }
                                    if let Some(lo) = off.param_minus_ret_ub {
                                        sum_dbm.add_le(pa, sa, lo);
                                    }
                                }
                            }
                            for (p_idx, effect) in &summary.mut_param_len_effects {
                                if let Some(p) = fun.signature.params.get(*p_idx)
                                    && let Some(pname) = &p.name
                                    && let Some(pid) = self.resolve(pname.span)
                                {
                                    let place = crate::solver::Place::local(pid);
                                    let cur_len = crate::solver::Atom::Len(place.clone());
                                    let pre_len = crate::solver::Atom::EntryLen(place);
                                    match effect {
                                        crate::proofs::PostLenEffect::PreservesLen => {
                                            sum_dbm.add_eq(cur_len, pre_len, 0);
                                        }
                                        crate::proofs::PostLenEffect::ExactDelta(d) => {
                                            sum_dbm.add_eq(cur_len, pre_len, *d);
                                        }
                                        crate::proofs::PostLenEffect::BoundedDelta {
                                            min_delta,
                                            max_delta,
                                        } => {
                                            if let Some(lo) = min_delta
                                                && let Some(neg) = lo.checked_neg()
                                            {
                                                sum_dbm.add_le(
                                                    pre_len.clone(),
                                                    cur_len.clone(),
                                                    neg,
                                                );
                                            }
                                            if let Some(hi) = max_delta {
                                                sum_dbm.add_le(cur_len, pre_len, *hi);
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                            }
                            let mut probe_env = local.clone();
                            probe_env.flags.shadow = true;
                            for wp in &fun.signature.where_proofs {
                                let syntax::WhereProofKind::Exit(pred) = &wp.kind else {
                                    continue;
                                };
                                let mut scratch = sum_dbm.clone();
                                let lowered = match pred {
                                    syntax::RefinementPred::Named(path) => self
                                        .extract_where_proof(path)
                                        .filter(|(_, args)| {
                                            args.is_empty() || matches!(args.as_slice(), [None])
                                        })
                                        .and_then(|(tf_id, _)| {
                                            self.lower_and_instantiate_proof(
                                                &probe_env,
                                                &mut scratch,
                                                tf_id,
                                                &[crate::proofs::ProofArgVal::Atom(
                                                    ret_atom.clone(),
                                                )],
                                            )
                                            .ok()
                                            .flatten()
                                        }),
                                    syntax::RefinementPred::Expr(expr) => {
                                        self.lower_expr_to_pred(&probe_env, &mut scratch, *expr)
                                    }
                                    _ => None,
                                };
                                if let Some(goal) = lowered
                                    && scratch.entails_direct(&goal)
                                {
                                    self.proofs.redundant_private_postconditions.insert(wp.span);
                                }
                            }
                        }
                        self.proof_scratch.private_fn_summaries.insert(id, summary);
                    }
                }
            }
            self.drain_pending_infer_checks(infer_mark);
        } else if let Some((prev_captured, prev_shared_escaped)) = prev_local_escapes {
            self.locals.captured_locals = prev_captured;
            self.locals.shared_escaped_locals = prev_shared_escaped;
        }
    }

    fn collect_captured_locals(
        &mut self,
        file: lang_source::span::FileId,
        expr: syntax::ExprId,
        helpers: &[StmtId],
    ) {
        use lang_syntax::visit::{AstVisitor, walk_expr, walk_stmt};

        struct CapturedLocalsCollector<'a> {
            hir: &'a lang_hir::Program,
            captured: &'a mut HashSet<DefinitionId>,
            shared_escaped: &'a mut HashSet<DefinitionId>,
        }

        impl<'ast> AstVisitor<'ast> for CapturedLocalsCollector<'_> {
            fn visit_ty(&mut self, _ast: &'ast syntax::Ast, _id: syntax::TypeId) {}

            fn visit_handler(&mut self, ast: &'ast syntax::Ast, handler: &'ast syntax::Handler) {
                let span = ast.expr(handler.value).span;
                for (_, id) in self.hir.references_within(span) {
                    let def_span = self.hir.definition(id).name.span;
                    if !(def_span.file == span.file
                        && def_span.start >= span.start
                        && def_span.end <= span.end)
                    {
                        self.captured.insert(id);
                        if handler.mode == Mode::Shared {
                            self.shared_escaped.insert(id);
                        }
                    }
                }
                self.visit_expr(ast, handler.value);
            }

            fn visit_stmt(&mut self, ast: &'ast syntax::Ast, id: StmtId) {
                match &ast.stmt(id).value.kind {
                    StmtKind::Function(nested) => {
                        if let Some(b) = nested.body {
                            let span = ast.expr(b).span;
                            for (_, ref_id) in self.hir.references_within(span) {
                                self.captured.insert(ref_id);
                            }
                        }
                        self.visit_stmt_list(ast, &nested.helpers);
                    }
                    StmtKind::Binding(binding) => {
                        if binding.storage.mode == Mode::Shared
                            && let Some(val) = binding.value
                        {
                            let span = ast.expr(val).span;
                            for (_, ref_id) in self.hir.references_within(span) {
                                self.shared_escaped.insert(ref_id);
                            }
                        }
                        walk_stmt(self, ast, id);
                    }
                    _ => walk_stmt(self, ast, id),
                }
            }

            fn visit_expr(&mut self, ast: &'ast syntax::Ast, id: syntax::ExprId) {
                match &ast.expr(id).value {
                    syntax::Expr::Closure { body, .. } => {
                        let span = ast.expr(*body).span;
                        for (_, ref_id) in self.hir.references_within(span) {
                            let def_span = self.hir.definition(ref_id).name.span;
                            if !(def_span.file == span.file
                                && def_span.start >= span.start
                                && def_span.end <= span.end)
                            {
                                self.captured.insert(ref_id);
                            }
                        }
                        self.visit_expr(ast, *body);
                        return;
                    }
                    syntax::Expr::Unary { op, value } if op.value == "^mut" => {
                        let span = ast.expr(*value).span;
                        for (_, ref_id) in self.hir.references_within(span) {
                            let def_span = self.hir.definition(ref_id).name.span;
                            if !(def_span.file == span.file
                                && def_span.start >= span.start
                                && def_span.end <= span.end)
                            {
                                self.shared_escaped.insert(ref_id);
                            }
                        }
                    }
                    syntax::Expr::Call { args, .. } => {
                        for arg in args {
                            if arg.mode == Mode::Shared {
                                let span = ast.expr(arg.value).span;
                                for (_, ref_id) in self.hir.references_within(span) {
                                    self.shared_escaped.insert(ref_id);
                                }
                            }
                        }
                    }
                    syntax::Expr::Pipeline { mode, value, .. } if *mode == Mode::Shared => {
                        let span = ast.expr(*value).span;
                        for (_, ref_id) in self.hir.references_within(span) {
                            self.shared_escaped.insert(ref_id);
                        }
                    }
                    syntax::Expr::Record { fields, .. } => {
                        for field in fields {
                            if field.storage.mode == Mode::Shared {
                                if let Some(val) = field.explicit_value() {
                                    let span = ast.expr(val).span;
                                    for (_, ref_id) in self.hir.references_within(span) {
                                        self.shared_escaped.insert(ref_id);
                                    }
                                } else {
                                    for (_, ref_id) in self.hir.references_within(field.name.span) {
                                        self.shared_escaped.insert(ref_id);
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
                walk_expr(self, ast, id);
            }
        }

        let ast = self.ast(file);
        let mut collector = CapturedLocalsCollector {
            hir: self.hir,
            captured: &mut self.locals.captured_locals,
            shared_escaped: &mut self.locals.shared_escaped_locals,
        };
        collector.visit_expr(ast, expr);
        collector.visit_stmt_list(ast, helpers);
    }

    pub(crate) fn top_level_statement(&mut self, env: &mut Env, item: StmtId) {
        if self.hir.pending_library_item(env.ctx.file, item) {
            return;
        }
        let node = self.ast(env.ctx.file).stmt(item);
        if let StmtKind::Expr(expr) = &node.value.kind {
            let expr_node = self.ast(env.ctx.file).expr(*expr);
            let expr_span = expr_node.span;
            let eval_target = match &expr_node.value {
                syntax::Expr::Meta(inner) => Some(*inner),
                syntax::Expr::If { is_meta: true, .. }
                | syntax::Expr::Match { is_meta: true, .. }
                | syntax::Expr::GuardMatch { is_meta: true, .. }
                | syntax::Expr::Per { is_meta: true, .. } => Some(*expr),
                _ => None,
            };
            if let Some(target) = eval_target {
                let mut local = Box::new(env.clone());
                local.ctx.phase = Phase::MetaValue;
                local.flags.static_boundary = Some(expr_span);
                local.clear_effects_seen();
                let ty = self.expr(&mut local, target, Some(&Ty::Unit));
                let norm = self.normalize(&ty);
                self.types.insert(expr_span, norm.clone());
                if !env.flags.shadow && local.has_effects_seen() {
                    self.error(
                        Code::E0810,
                        expr_span,
                        "compile-time meta expression cannot perform runtime effects",
                    );
                }
                let is_unit_or_never = matches!(norm, Ty::Unit | Ty::Never | Ty::Unknown);
                if !env.flags.shadow && !is_unit_or_never {
                    self.error(
                        Code::E0301,
                        expr_span,
                        "top-level 'meta' statement must evaluate to '()' or 'never' (use 'meta let NAME = ...' to bind a compile-time constant)",
                    );
                }
                if !env.flags.shadow && is_unit_or_never {
                    self.stage_static_expr(&local, target, expr_span);
                }
                return;
            }
        }
        let _ = self.statement(env, item, false);
    }

    pub(crate) fn statement(&mut self, env: &mut Env, item: StmtId, _tail: bool) -> Ty {
        let node = self.ast(env.ctx.file).stmt(item);
        if !node.value.attrs.is_empty() {
            let target_tag = match &node.value.kind {
                StmtKind::Type(_) => Some("TypeDecl"),
                StmtKind::Effect { .. } => Some("Effect"),
                StmtKind::Sub { .. } => Some("Sub"),
                StmtKind::Function(fun) => {
                    let is_op = self
                        .resolve(fun.name.span)
                        .is_some_and(|id| self.hir.operation_effect(id).is_some());
                    Some(if is_op { "EffectOp" } else { "Fn" })
                }
                _ => None,
            };
            if let StmtKind::Type(decl) = &node.value.kind {
                let mut attr_env = env.clone();
                let type_params = decl.type_params();
                self.generic_env(&mut attr_env, type_params);
                let decl_param_ids: Vec<DefinitionId> = type_params
                    .iter()
                    .filter_map(|p| self.resolve(p.name.span))
                    .collect();
                self.check_attr_specs_with_params(
                    &attr_env,
                    &node.value.attrs,
                    target_tag,
                    Some(&decl_param_ids),
                );
            } else {
                self.check_attr_specs(env, &node.value.attrs, target_tag);
            }
            if let StmtKind::Function(fun) = &node.value.kind
                && !env.flags.shadow
            {
                self.check_interrupt_attr(env, &node.value.attrs, fun);
            }
        }
        match &node.value.kind {
            StmtKind::Binding(binding) => {
                let syntax::Binding {
                    pattern,
                    ty,
                    value,
                    fallback,
                    is_meta,
                    storage,
                } = binding.as_ref();
                let mut env_meta;
                let local = if *is_meta {
                    env_meta = env.clone();
                    env_meta.ctx.phase = Phase::MetaValue;
                    if env.ctx.phase == Phase::Runtime {
                        env_meta.flags.static_boundary = Some(node.span);
                    }
                    &mut env_meta
                } else {
                    &mut *env
                };
                let mut deferred_guard_only_ty: Option<syntax::TypeId> = None;
                let expect = if let Some(ty) = ty {
                    self.reject_colon_refinement(local, *ty);
                    let guard_only = match &self.ast(local.ctx.file).ty(*ty).value {
                        syntax::Type::Refined(None, preds) if value.is_some() => {
                            let inferred_base = match preds.first() {
                                Some(syntax::RefinementPred::Range { start, end, .. }) => {
                                    if self.range_endpoints_are_f64(local, *start, *end) {
                                        Some(Ty::F64)
                                    } else {
                                        Some(Ty::Int)
                                    }
                                }
                                Some(syntax::RefinementPred::Named(path)) => {
                                    self.hir.resolve_static_proof_guard(path).and_then(|id| {
                                        let angle_args: Vec<_> = path
                                            .segments
                                            .last()
                                            .map(|s| s.arguments.clone())
                                            .unwrap_or_default();
                                        self.static_proof_subject_type(
                                            local,
                                            id,
                                            &angle_args,
                                            path.span,
                                        )
                                    })
                                }
                                Some(syntax::RefinementPred::In { target, .. }) => {
                                    self.infer_in_pred_base_ty(local, target)
                                }
                                _ => None,
                            };
                            Some(inferred_base)
                        }
                        _ => None,
                    };
                    match guard_only {
                        Some(Some(base_ty)) => {
                            let resolved = self.resolve_refined_type_with_base(local, *ty, base_ty);
                            if !local.flags.shadow {
                                self.check_stable_refinements(
                                    &resolved,
                                    self.ast(local.ctx.file).ty(*ty).span,
                                );
                            }
                            Some(resolved)
                        }
                        Some(None) => {
                            deferred_guard_only_ty = Some(*ty);
                            None
                        }
                        None => {
                            let resolved = self.type_expr(local, *ty);
                            if !local.flags.shadow {
                                self.check_stable_refinements(
                                    &resolved,
                                    self.ast(local.ctx.file).ty(*ty).span,
                                );
                            }
                            Some(resolved)
                        }
                    }
                } else {
                    None
                };
                let has_static_refinement = ty.is_some_and(|ty_id| {
                    matches!(
                        self.ast(local.ctx.file).ty(ty_id).value,
                        syntax::Type::Refined(..)
                    )
                });
                if fallback.is_some() && has_static_refinement {
                    let diag_span = ty
                        .map(|ty_id| self.ast(local.ctx.file).ty(ty_id).span)
                        .unwrap_or(node.span);
                    self.error(
                        Code::E0810,
                        diag_span,
                        "static refinement '|>' cannot be tested in 'let ... else'; use 'if in(...)' or a runtime predicate function",
                    );
                }
                let binding_infer_mark = self.pending_infer_checks.len();
                let top_const_def = if !*is_meta && local.fn_ctx.return_scope.is_none() {
                    if let syntax::Pattern::Binding(_, name) =
                        &self.ast(local.ctx.file).pattern(*pattern).value
                    {
                        self.resolve(name.span)
                            .filter(|&id| self.hir.definition(id).kind == DefinitionKind::Constant)
                    } else {
                        None
                    }
                } else {
                    None
                };
                let prev_allowed_static = self.allowed_static_init_expr;
                let prev_allowed_const = self.allowed_static_init_const;
                if let (Some(const_id), Some(expr)) = (top_const_def, value) {
                    self.allowed_static_init_expr = Some((local.ctx.file, *expr));
                    self.allowed_static_init_const = Some(const_id);
                }
                let mut expect = expect;
                let inferred = match (value, &expect) {
                    (Some(expr), Some(ty)) => {
                        let res = self.receive(local, *expr, ty);
                        if !local.flags.shadow
                            && !*is_meta
                            && !storage.variable
                            && fallback.is_none()
                            && let Some(ty_id) = binding.ty
                        {
                            let norm_ann = self.normalize(ty);
                            let val_span = self.ast(local.ctx.file).expr(*expr).span;
                            if !Self::ty_contains_refinement(&norm_ann)
                                && !matches!(
                                    norm_ann,
                                    Ty::Unknown
                                        | Ty::Never
                                        | Ty::Infer(_)
                                        | Ty::Callable(_)
                                        | Ty::Record(_, true)
                                )
                                && !self.expr_may_rely_on_expected(local, *expr)
                                && self
                                    .types
                                    .get(&val_span)
                                    .is_some_and(|rhs| self.normalize(rhs) == norm_ann)
                            {
                                let ann_span = self.ast(local.ctx.file).ty(ty_id).span;
                                self.proofs.redundant_local_annotations.insert(ann_span);
                            }
                        }
                        if !local.flags.shadow
                            && fallback.is_none()
                            && Self::ty_contains_refinement(&self.normalize(ty))
                        {
                            let expr_span = self.ast(local.ctx.file).expr(*expr).span;
                            self.verify_ty_refinements(
                                local,
                                *expr,
                                ty,
                                expr_span,
                                "binding value does not satisfy refined type",
                            );
                        }
                        res
                    }
                    (Some(expr), None) => {
                        let res = self.expr(local, *expr, None);
                        if let Some(ty_id) = deferred_guard_only_ty {
                            let resolved =
                                self.resolve_refined_type_with_base(local, ty_id, res.clone());
                            if !local.flags.shadow {
                                self.check_stable_refinements(
                                    &resolved,
                                    self.ast(local.ctx.file).ty(ty_id).span,
                                );
                                if fallback.is_none()
                                    && Self::ty_contains_refinement(&self.normalize(&resolved))
                                {
                                    let expr_span = self.ast(local.ctx.file).expr(*expr).span;
                                    self.verify_ty_refinements(
                                        local,
                                        *expr,
                                        &resolved,
                                        expr_span,
                                        "binding value does not satisfy refined type",
                                    );
                                }
                            }
                            expect = Some(resolved);
                        }
                        res
                    }
                    (None, Some(ty)) => ty.clone(),
                    (None, None) => Ty::Unknown,
                };
                self.allowed_static_init_expr = prev_allowed_static;
                self.allowed_static_init_const = prev_allowed_const;
                if let Some(fallback) = fallback {
                    let mut fb_env = local.clone();
                    if let Some(val_expr) = value {
                        self.negate_pattern_proofs(&mut fb_env, *pattern, *val_expr);
                        self.apply_pop_branch_proof(&mut fb_env, *pattern, *val_expr, false);
                    }
                    let otherwise = self.expr(&mut fb_env, *fallback, None);
                    local.merge_effects_from(&fb_env);
                    if otherwise != Ty::Never && otherwise != Ty::Unknown {
                        self.error(
                            Code::E0321,
                            self.ast(local.ctx.file).expr(*fallback).span,
                            "let else must transfer control",
                        );
                    }
                    if let Some(val_expr) = value {
                        self.apply_pop_branch_proof(local, *pattern, *val_expr, true);
                    }
                }
                let inferred = expect.unwrap_or(inferred);
                if fallback.is_none()
                    && !matches!(
                        self.ast(local.ctx.file).pattern(*pattern).value,
                        syntax::Pattern::Wildcard
                    )
                    && !matches!(inferred, Ty::Unknown | Ty::Never)
                {
                    let shape = self.pattern_shape(local, *pattern, &inferred);
                    let dbm_irrefutable = value.is_some_and(|val_expr| {
                        let mut neg_env = local.clone();
                        self.negate_pattern_proofs(&mut neg_env, *pattern, val_expr);
                        neg_env.flow.refinements.dbm.unsat
                    });
                    if !dbm_irrefutable
                        && self.useful(local, &[shape], crate::coverage::Shape::Any, &inferred)
                    {
                        self.error(
                            Code::E0345,
                            self.ast(local.ctx.file).pattern(*pattern).span,
                            "binding pattern can fail; add let else",
                        );
                    }
                }
                let mut meta_binding_val: Option<(DefinitionId, Value)> = None;
                if inferred.contains_type_fn() && (*is_meta || local.ctx.phase == Phase::Runtime) {
                    self.error(
                        Code::E0810,
                        node.span,
                        "type function type 'type fn(...) -> ...' is only valid in the static type layer",
                    );
                } else if (*is_meta || local.ctx.phase == Phase::Runtime)
                    && inferred.contains_fragment()
                {
                    self.error(
                        Code::E0816,
                        node.span,
                        "a code fragment cannot escape into runtime or meta let storage",
                    );
                } else if inferred.contains_type_value()
                    && (*is_meta || local.ctx.phase == Phase::Runtime)
                {
                    self.error(
                        Code::E0816,
                        node.span,
                        "type values cannot escape into runtime or meta let storage",
                    );
                } else if *is_meta
                    && !self.meta_exportable(local, &inferred, &mut HashSet::new(), false)
                {
                    self.error(
                        Code::E0816,
                        node.span,
                        "callable or resource cannot escape a static root",
                    );
                } else if *is_meta
                    && let Some(value) = value
                    && let Some(val) = self.eval_root(local, *value, true)
                    && let syntax::Pattern::Binding(_, name) =
                        &self.ast(local.ctx.file).pattern(*pattern).value
                    && let Some(id) = self.resolve(name.span)
                {
                    meta_binding_val = Some((id, val));
                } else if !*is_meta
                    && !storage.variable
                    && fallback.is_none()
                    && local.ctx.phase != Phase::Runtime
                    && let Some(value) = value
                    && let syntax::Pattern::Binding(_, name) =
                        &self.ast(local.ctx.file).pattern(*pattern).value
                    && let Some(id) = self.resolve(name.span)
                {
                    let mut concrete = local.clone();
                    concrete.flags.require_concrete_types = true;
                    let val_span = self.ast(local.ctx.file).expr(*value).span;
                    let eval_res = self.evaluate_static(&concrete, *value);
                    if let Some(val) = self.finish_eval_unrecorded(val_span, eval_res, false) {
                        meta_binding_val = Some((id, val));
                    }
                }
                let pat_ty = if (storage.mode == Mode::Mut || storage.variable) && ty.is_none() {
                    Self::strip_top_flow_guards(&inferred)
                } else {
                    inferred.clone()
                };
                self.pattern(local, *pattern, &pat_ty);
                if !*is_meta {
                    let gadt_eqs = self.gadt_arm_equations(local, *pattern, &pat_ty);
                    self.apply_gadt_equations(local, &gadt_eqs);
                }
                self.seed_binding_proofs(local, *pattern, *value, storage.variable);
                if !*is_meta
                    && !local.flags.shadow
                    && ty.is_none()
                    && fallback.is_none()
                    && let Some(val_expr) = *value
                    && let syntax::Pattern::Binding(_, name) =
                        &self.ast(local.ctx.file).pattern(*pattern).value
                    && let Some(local_id) = self.resolve(name.span)
                {
                    match (
                        &self.ast(local.ctx.file).expr(val_expr).value,
                        self.normalize(&pat_ty),
                    ) {
                        (syntax::Expr::MappedTuple { .. }, Ty::Unknown) if storage.is_plain() => {
                            // The arity is still unknown. Keep the initializer's facts so
                            // later writes cannot justify an earlier snapshot.
                            self.proof_scratch
                                .deferred_tuple_bindings
                                .insert(local_id, (val_expr, local.flow.refinements.clone()));
                        }
                        (syntax::Expr::Array(items), Ty::Array(m))
                            if items.is_empty()
                                && matches!(self.normalize(&m.ty), Ty::Infer(_)) =>
                        {
                            self.register_deferred_container(local_id, false);
                        }
                        (syntax::Expr::Map(items), Ty::Map(_, m))
                            if items.is_empty()
                                && matches!(self.normalize(&m.ty), Ty::Infer(_)) =>
                        {
                            self.register_deferred_container(local_id, true);
                        }
                        _ => {}
                    }
                }
                let norm_inferred = self.normalize(&inferred);
                let force_live = storage.variable
                    || storage.mode != Mode::Plain
                    || norm_inferred.contains_live_member_schema();
                let mut bound_ids = Vec::new();
                self.collect_pattern_defs(local, *pattern, &mut bound_ids);
                for id in bound_ids {
                    if let Some(bound_ty) = self.bindings.get(&id).cloned() {
                        self.seed_type_invariants(
                            local,
                            &crate::solver::Place::local(id),
                            &bound_ty,
                        );
                    }
                    let live_callable = self
                        .bindings
                        .get(&id)
                        .cloned()
                        .is_some_and(|t| self.carries_live_callable_ty(local, &t));
                    let bound_live = force_live
                        || live_callable
                        || self
                            .bindings
                            .get(&id)
                            .cloned()
                            .is_some_and(|t| self.normalize(&t).contains_live_member_schema());
                    if bound_live {
                        self.locals.live.insert(id);
                        if storage.mode != Mode::Plain || live_callable {
                            self.locals.live_mode_defs.insert(id);
                        }
                        let shared_escaped = self.locals.shared_escaped_locals.contains(&id);
                        if storage.mode == Mode::Shared || shared_escaped {
                            self.locals.shared_live.insert(id);
                        } else if storage.mode == Mode::Mut && !storage.variable {
                            self.locals.exclusive_mut_locals.insert(id);
                        }
                        let is_confined = self.hir.definition(id).kind == DefinitionKind::Local
                            && !self.locals.captured_locals.contains(&id)
                            && !shared_escaped
                            && ((storage.mode == Mode::Mut && !storage.variable)
                                || (storage.variable
                                    && storage.mode == Mode::Plain
                                    && self.is_non_writable_ty(local, &norm_inferred)));
                        if is_confined {
                            self.locals.confined_locals.insert(id);
                        }
                    }
                }
                if !storage.variable
                    && storage.mode == Mode::Plain
                    && ty.is_none()
                    && self.pending_infer_checks.len() == binding_infer_mark
                    && value.is_some_and(|value| {
                        matches!(
                            self.ast(local.ctx.file).expr(value).value,
                            syntax::Expr::Closure { .. }
                        )
                    })
                    && let syntax::Pattern::Binding(_, name) =
                        &self.ast(local.ctx.file).pattern(*pattern).value
                    && let Some(definition) = self.resolve(name.span)
                    && self.hir.definition(definition).kind == DefinitionKind::Local
                {
                    self.guards.schemes.insert(definition);
                }
                if *is_meta {
                    let updated_dbm = local.flow.refinements.dbm.clone();
                    env.flow.refinements.dbm = updated_dbm;
                }
                if let Some((id, val)) = meta_binding_val {
                    env.generics_mut()
                        .values
                        .insert(id, crate::GenericValue::Data(val));
                }
            }
            StmtKind::Expr(expr) => {
                return self.expr(env, *expr, None);
            }
            StmtKind::Function(fun) => {
                if self.hir.is_embedded_stdlib_file(env.ctx.file)
                    && fun.body.is_some()
                    && let Some(fn_id) = self.resolve(fun.name.span)
                    && self
                        .reachable_stdlib
                        .as_ref()
                        .is_some_and(|set| !set.contains(&fn_id))
                {
                    self.collect_export_proofs(env.ctx.file, fn_id, fun);
                    return Ty::Unit;
                }
                self.function(env, fun);
            }
            StmtKind::Sub { name, items, .. } => {
                if let Some(id) = self.resolve(name.span)
                    && let DefinitionKind::Namespace(scope) = self.hir.definition(id).kind
                {
                    let mut sub = Env::new(env.ctx.file, scope);
                    for &item in items {
                        let infer_mark = self.pending_infer_checks.len();
                        self.top_level_statement(&mut sub, item);
                        self.drain_pending_infer_checks(infer_mark);
                    }
                }
            }
            StmtKind::Type(decl) => {
                if let Some(id) = self.resolve(decl.name.span) {
                    let _ = self.adt_layout_attrs(id);
                    let _ = self.adt_portability_attrs(id);
                }
                let mut local = env.clone();
                self.validate_defaults(&local, &decl.generics);
                self.generic_env(&mut local, &decl.generics);
                self.nominal_fields(&mut local, decl);
                match &decl.definition {
                    TypeDefinition::Data(ty) => {
                        let prev_domain = local.flags.allow_domain;
                        if decl.kind == lang_syntax::syntax::TypeKind::Alias {
                            local.flags.allow_domain = true;
                        }
                        let nominal_adt = (decl.kind == lang_syntax::syntax::TypeKind::Nominal)
                            .then(|| self.resolve(decl.name.span))
                            .flatten()
                            .and_then(|id| {
                                let self_args = decl
                                    .generics
                                    .iter()
                                    .filter_map(|p| self.resolve(p.name.span))
                                    .map(|pid| GenericValue::Type(Ty::Param(pid)))
                                    .collect();
                                match self.adt(id, decl, self_args) {
                                    Ty::Adt(adt) => Some(adt),
                                    _ => None,
                                }
                            });
                        let pushed_rep = if let Some(ref adt) = nominal_adt {
                            self.guards.rep_active.push(Arc::clone(adt));
                            true
                        } else {
                            false
                        };
                        let representation = self.type_expr(&mut local, *ty);
                        if nominal_adt.is_some() && representation.contains_fragment() {
                            self.error(
                                Code::E0816,
                                self.ast(local.ctx.file).ty(*ty).span,
                                "a nominal representation cannot store a code fragment",
                            );
                        }
                        if pushed_rep {
                            self.guards.rep_active.pop();
                        }
                        local.flags.allow_domain = prev_domain;
                        if !local.flags.shadow {
                            self.check_stable_refinements(
                                &representation,
                                self.ast(local.ctx.file).ty(*ty).span,
                            );
                        }
                        if decl.kind == lang_syntax::syntax::TypeKind::Nominal
                            && let Some(id) = self.resolve(decl.name.span)
                        {
                            let peeled_ast =
                                lang_hir::Program::peel_refined_ty(self.ast(local.ctx.file), *ty);
                            if let syntax::Type::Record { fields, .. } =
                                &self.ast(local.ctx.file).ty(peeled_ast).value
                            {
                                let mut vis_map = BTreeMap::new();
                                for f in fields {
                                    if f.visibility != syntax::RepVisibility::Transparent {
                                        vis_map.insert(f.name.value.clone(), f.visibility);
                                    }
                                }
                                if !vis_map.is_empty() {
                                    self.adts.field_visibilities.insert(id, vis_map);
                                }
                            }
                            let self_args = decl
                                .generics
                                .iter()
                                .filter_map(|p| self.resolve(p.name.span))
                                .map(|pid| GenericValue::Type(Ty::Param(pid)))
                                .collect();
                            if let Ty::Adt(self_adt) = self.adt(id, decl, self_args) {
                                let mut active = vec![self_adt];
                                let mut cur = self.normalize(&representation);
                                while let Ty::Adt(adt) = &cur {
                                    if adt.kind != AdtKind::Nominal {
                                        break;
                                    }
                                    if active
                                        .iter()
                                        .rev()
                                        .find(|outer| outer.definition == adt.definition)
                                        .is_some_and(|outer| {
                                            !crate::nested_type_argument(outer, adt)
                                        })
                                    {
                                        self.error(
                                            Code::E0313,
                                            decl.name.span,
                                            "cyclic nominal wrapper type",
                                        );
                                        break;
                                    }
                                    active.push(Arc::clone(adt));
                                    let Some(next) = self.representation(&local, adt) else {
                                        break;
                                    };
                                    cur = self.normalize(&next);
                                }
                            }
                            let has_sealed_rep = decl.rep_vis.is_sealed()
                                || self.adts.field_visibilities.contains_key(&id);
                            if has_sealed_rep
                                && !decl.is_linear
                                && self.is_must_consume_ty(&local, &representation)
                            {
                                self.error(
                                    Code::E0625,
                                    decl.name.span,
                                    "sealed type wrapping a must-consume payload must be declared 'linear type nom' or 'linear type sum'",
                                );
                            }
                            if matches!(representation.erased_base(), Ty::Record(..)) {
                                self.adts.record_adts.insert(id);
                            }
                            self.adts.nominal_layouts.insert(id, representation.clone());
                            if !decl.generics.is_empty()
                                && (self.ty_depends_on_static_eval(
                                    local.ctx.file,
                                    *ty,
                                    &mut HashSet::new(),
                                ) || any_ty(&representation, &mut |t| matches!(t, Ty::Unknown)))
                            {
                                self.adts.dependent_adts.insert(id);
                            }
                            let rep_has_refinement = matches!(
                                self.normalize(&representation),
                                Ty::Refined(..) | Ty::Literal(_)
                            );
                            if rep_has_refinement {
                                let has_live = self.contains_live_member_schema_deep(
                                    &local,
                                    &representation,
                                    &mut HashSet::new(),
                                );
                                if has_live {
                                    if self.is_valid_sub_sealed_mutable_invariant(
                                        &local,
                                        id,
                                        decl,
                                        &representation,
                                    ) {
                                        self.adts.mutable_invariant_adts.insert(id);
                                    } else {
                                        self.error(
                                            Code::E0356,
                                            decl.name.span,
                                            "type with static invariant cannot contain mutable, var, ref, or live member storage unless mutable fields are 'sub'-sealed without 'ref' or '^mut' members",
                                        );
                                    }
                                }
                                if !has_sealed_rep {
                                    self.collect_type_invariant_exports(local.ctx.file, id, decl);
                                }
                            }
                        }
                    }
                    TypeDefinition::Sum(decl_variants) => {
                        if let Some(id) = self.resolve(decl.name.span) {
                            let decl_param_ids: Vec<DefinitionId> = decl
                                .generics
                                .iter()
                                .filter_map(|p| self.resolve(p.name.span))
                                .collect();
                            let decl_param_set: HashSet<DefinitionId> =
                                decl_param_ids.iter().copied().collect();
                            let args: Vec<GenericValue> = decl_param_ids
                                .iter()
                                .map(|&pid| GenericValue::Type(Ty::Param(pid)))
                                .collect();
                            let has_gadt_result = decl_variants.iter().any(|v| {
                                matches!(
                                    v,
                                    syntax::Variant::Constructor {
                                        result: Some(_),
                                        ..
                                    }
                                )
                            });
                            if has_gadt_result {
                                self.adts.gadt_sums.insert(id);
                                self.adts.dependent_adts.insert(id);
                                let mut indices_map: BTreeMap<String, Vec<GenericValue>> =
                                    BTreeMap::new();
                                for v in decl_variants {
                                    match v {
                                        syntax::Variant::Spread(t) => {
                                            let sp = self.ast(local.ctx.file).ty(*t).span;
                                            self.error(
                                                Code::E0366,
                                                sp,
                                                "sum spread is not supported on GADT sum types",
                                            );
                                        }
                                        syntax::Variant::Constructor {
                                            name,
                                            payload,
                                            result,
                                            ..
                                        } => {
                                            let res_args = if let Some(res_ty_id) = result {
                                                let res_node =
                                                    self.ast(local.ctx.file).ty(*res_ty_id);
                                                let res_span = res_node.span;
                                                if let syntax::Type::Named(path) = &res_node.value
                                                    && self.resolve(path.span) == Some(id)
                                                {
                                                    let last_args =
                                                        path.segments.last().map_or(&[][..], |s| {
                                                            s.arguments.as_slice()
                                                        });
                                                    let mut check_env = local.clone();
                                                    self.generic_env(
                                                        &mut check_env,
                                                        &decl.generics,
                                                    );
                                                    let (resolved_args, res_env) = self
                                                        .type_arguments(
                                                            &mut check_env,
                                                            id,
                                                            &decl.generics,
                                                            last_args,
                                                            path.span,
                                                        );
                                                    if !res_env.generics.sym_values.is_empty() {
                                                        self.error(
                                                            Code::E0814,
                                                            res_span,
                                                            "GADT variant result arguments cannot contain runtime or symbolic expressions",
                                                        );
                                                    }
                                                    for arg in &resolved_args {
                                                        if let GenericValue::Type(t) = arg {
                                                            let norm = self.normalize(t);
                                                            if any_ty(&norm, &mut |u| {
                                                                matches!(u, Ty::Refined(..))
                                                            }) {
                                                                self.error(
                                                                    Code::E0366,
                                                                    res_span,
                                                                    "GADT variant result indices cannot contain static refinements",
                                                                );
                                                            }
                                                            if any_ty(
                                                                &norm,
                                                                &mut |u| matches!(u, Ty::Param(p) if !decl_param_set.contains(p)),
                                                            ) {
                                                                self.error(
                                                                    Code::E0366,
                                                                    res_span,
                                                                    "GADT variant result indices can only reference the enclosing sum's own generic parameters",
                                                                );
                                                            }
                                                            let is_bare_decl_param = matches!(
                                                                norm,
                                                                Ty::Param(p) if decl_param_set.contains(&p)
                                                            );
                                                            if !is_bare_decl_param
                                                                && any_ty(
                                                                    &norm,
                                                                    &mut |u| matches!(u, Ty::Param(p) if decl_param_set.contains(p)),
                                                                )
                                                            {
                                                                self.error(
                                                                    Code::E0366,
                                                                    res_span,
                                                                    "GADT variant result argument cannot nest an enclosing type parameter inside a compound type",
                                                                );
                                                            }
                                                        }
                                                    }
                                                    let exposed_params: HashSet<DefinitionId> =
                                                        resolved_args
                                                            .iter()
                                                            .filter_map(|arg| match arg {
                                                                GenericValue::Type(t) => {
                                                                    match self.normalize(t) {
                                                                        Ty::Param(p)
                                                                            if decl_param_set
                                                                                .contains(&p) =>
                                                                        {
                                                                            Some(p)
                                                                        }
                                                                        _ => None,
                                                                    }
                                                                }
                                                                _ => None,
                                                            })
                                                            .collect();
                                                    if let Some(payload_items) = payload {
                                                        for &(_, pty_id) in payload_items {
                                                            let pty = self
                                                                .type_expr(&mut check_env, pty_id);
                                                            let norm_pty = self.normalize(&pty);
                                                            if any_ty(&norm_pty, &mut |u| {
                                                                matches!(
                                                                    u,
                                                                    Ty::Param(p)
                                                                        if decl_param_set.contains(p)
                                                                            && !exposed_params
                                                                                .contains(p)
                                                                )
                                                            }) {
                                                                let pspan = self
                                                                    .ast(local.ctx.file)
                                                                    .ty(pty_id)
                                                                    .span;
                                                                self.error(
                                                                    Code::E0366,
                                                                    pspan,
                                                                    "GADT variant payload references a type parameter not exposed in the variant result (existential types are not supported)",
                                                                );
                                                            }
                                                        }
                                                    }
                                                    let res_adt =
                                                        self.adt(id, decl, resolved_args.clone());
                                                    self.types.insert(res_span, res_adt);
                                                    resolved_args
                                                } else {
                                                    self.error(
                                                        Code::E0366,
                                                        res_span,
                                                        "GADT variant result must instantiate the enclosing sum type",
                                                    );
                                                    args.clone()
                                                }
                                            } else {
                                                args.clone()
                                            };
                                            indices_map.insert(name.value.clone(), res_args);
                                        }
                                    }
                                }
                                self.adts.sum_variant_indices.insert(id, indices_map);
                            }
                            if let Ty::Adt(adt) = self.adt(id, decl, args) {
                                let variants = self.sum_variants(&adt);
                                let is_dependent = has_gadt_result
                                    || (!decl.generics.is_empty()
                                        && (variants.values().flatten().any(|payload| {
                                            any_ty(payload, &mut |t| matches!(t, Ty::Unknown))
                                        }) || decl_variants.iter().any(|v| match v {
                                            syntax::Variant::Constructor {
                                                payload: Some(tys),
                                                ..
                                            } => tys.iter().any(|&(_, t)| {
                                                self.ty_depends_on_static_eval(
                                                    local.ctx.file,
                                                    t,
                                                    &mut HashSet::new(),
                                                )
                                            }),
                                            syntax::Variant::Constructor {
                                                payload: None, ..
                                            } => false,
                                            syntax::Variant::Spread(t) => self
                                                .ty_depends_on_static_eval(
                                                    local.ctx.file,
                                                    *t,
                                                    &mut HashSet::new(),
                                                ),
                                        })));
                                self.adts.sum_variant_payloads.insert(id, variants);
                                if is_dependent {
                                    self.adts.dependent_adts.insert(id);
                                }
                                if self.is_must_consume_ty(&local, &Ty::Adt(Arc::clone(&adt))) {
                                    if !has_gadt_result {
                                        self.adts.sum_must_consume.insert(id);
                                    }
                                    if decl.rep_vis.is_sealed() && !decl.is_linear {
                                        self.error(
                                            Code::E0625,
                                            decl.name.span,
                                            "sealed sum containing a must-consume payload must be declared 'linear type sum'",
                                        );
                                    }
                                }
                            }
                        }
                    }
                    TypeDefinition::Function(params, ret, body) => {
                        local.ctx.phase = Phase::TypeEval;
                        local.flags.checking_type_template = true;
                        // Style A well-formedness: if a type function starts with a value
                        // parameter, all value parameters must precede trailing type parameters,
                        // and value parameters may not carry defaults when trailing type
                        // parameters are present.
                        if params
                            .first()
                            .is_some_and(crate::forms::is_value_generic_param)
                        {
                            let v = params
                                .iter()
                                .take_while(|p| crate::forms::is_value_generic_param(p))
                                .count();
                            let (value_params, tail_params) = params.split_at(v);
                            for p in tail_params {
                                if crate::forms::is_value_generic_param(p) {
                                    self.error(
                                        Code::E0120,
                                        p.name.span,
                                        "type function value parameters must precede trailing type parameters",
                                    );
                                }
                            }
                            if !tail_params.is_empty() {
                                for p in value_params {
                                    if p.default.is_some() {
                                        self.error(
                                            Code::E0316,
                                            p.name.span,
                                            "value parameter cannot have a default when trailing type parameters are present",
                                        );
                                    }
                                }
                            }
                        }
                        self.validate_defaults(&local, params);
                        local.flags.allow_bare_type = true;
                        self.generic_env(&mut local, params);
                        match ret {
                            syntax::TypeFnReturn::Type(ret_ty_id) => {
                                let declared_ret = self.type_expr(&mut local, *ret_ty_id);
                                local.flags.allow_bare_type = false;
                                let decl_norm = self.normalize(&declared_ret).erased_base();
                                if !matches!(
                                    decl_norm,
                                    Ty::TypeValue(_)
                                        | Ty::TypeFn { .. }
                                        | Ty::Bool
                                        | Ty::Int
                                        | Ty::F32
                                        | Ty::F64
                                        | Ty::Str
                                        | Ty::Bytes
                                        | Ty::Param(_)
                                        | Ty::Never
                                        | Ty::Unknown
                                        | Ty::Infer(_)
                                ) && !self.is_float_scalar_in(&local.generics, &decl_norm)
                                {
                                    self.error(
                                        Code::E0306,
                                        self.ast(local.ctx.file).ty(*ret_ty_id).span,
                                        "type function must return `type`, a static predicate `type fn(...) -> ...`, or an erased scalar value (`bool`, `int`, `f32`, `f64`, `str`, `bytes`)",
                                    );
                                }
                                let ty = self.expr(&mut local, *body, Some(&declared_ret));
                                let norm = self.normalize(&ty).erased_base();
                                if !matches!(
                                    norm,
                                    Ty::TypeValue(_)
                                        | Ty::TypeFn { .. }
                                        | Ty::Bool
                                        | Ty::Int
                                        | Ty::F32
                                        | Ty::F64
                                        | Ty::Str
                                        | Ty::Bytes
                                        | Ty::Param(_)
                                        | Ty::Never
                                        | Ty::Unknown
                                        | Ty::Infer(_)
                                ) && !self.is_float_scalar_in(&local.generics, &norm)
                                {
                                    self.error(
                                        Code::E0306,
                                        self.ast(local.ctx.file).expr(*body).span,
                                        "type function must return `type`, a static predicate `type fn(...) -> ...`, or an erased scalar value (`bool`, `int`, `f32`, `f64`, `str`, `bytes`)",
                                    );
                                } else if !matches!(decl_norm, Ty::Unknown | Ty::Infer(_)) {
                                    self.require(
                                        &local,
                                        self.ast(local.ctx.file).expr(*body).span,
                                        &ty,
                                        &declared_ret,
                                    );
                                }
                            }
                            syntax::TypeFnReturn::Nominal => {
                                local.flags.allow_bare_type = false;
                                if let Some(id) = self.resolve(decl.name.span) {
                                    self.adts.dependent_adts.insert(id);
                                }
                                let expected_type_val = Ty::TypeValue(None);
                                let ty = self.expr(&mut local, *body, Some(&expected_type_val));
                                let norm = self.normalize(&ty).erased_base();
                                match &norm {
                                    Ty::TypeValue(Some(inner))
                                        if matches!(inner.as_ref(), Ty::SumSpec(_)) =>
                                    {
                                        self.error(
                                            Code::E0306,
                                            self.ast(local.ctx.file).expr(*body).span,
                                            "'type fn ... -> type nom' cannot return a 'sum { ... }' literal",
                                        );
                                    }
                                    Ty::TypeValue(_) | Ty::Never | Ty::Unknown | Ty::Infer(_) => {}
                                    _ => {
                                        self.error(
                                            Code::E0306,
                                            self.ast(local.ctx.file).expr(*body).span,
                                            "'type fn ... -> type nom' must return a quoted payload type '<Payload>'",
                                        );
                                    }
                                }
                                let mut checked_sealed_linear = false;
                                if params.is_empty()
                                    && let Some(id) = self.resolve(decl.name.span)
                                    && let Ty::Adt(adt) = self.adt(id, decl, Vec::new())
                                    && let Some(rep) = self.representation(&local, &adt)
                                {
                                    if matches!(rep.erased_base(), Ty::Record(..)) {
                                        self.adts.record_adts.insert(id);
                                    }
                                    self.adts.nominal_layouts.insert(id, rep.clone());
                                    checked_sealed_linear = true;
                                    if decl.rep_vis.is_sealed()
                                        && !decl.is_linear
                                        && self.is_must_consume_ty(&local, &rep)
                                    {
                                        self.error(
                                            Code::E0625,
                                            decl.name.span,
                                            "sealed type wrapping a must-consume payload must be declared 'linear type nom' or 'linear type sum'",
                                        );
                                    }
                                }
                                if !checked_sealed_linear
                                    && decl.rep_vis.is_sealed()
                                    && !decl.is_linear
                                    && self
                                        .type_fn_body_may_return_must_consume(&local, *body, false)
                                {
                                    self.error(
                                        Code::E0625,
                                        decl.name.span,
                                        "sealed type wrapping a must-consume payload must be declared 'linear type nom' or 'linear type sum'",
                                    );
                                }
                            }
                            syntax::TypeFnReturn::Sum => {
                                local.flags.allow_bare_type = false;
                                local.flags.allow_sum_literal = true;
                                if let Some(id) = self.resolve(decl.name.span) {
                                    self.adts.dependent_adts.insert(id);
                                }
                                let expected_type_val = Ty::TypeValue(None);
                                let ty = self.expr(&mut local, *body, Some(&expected_type_val));
                                local.flags.allow_sum_literal = false;
                                let norm = self.normalize(&ty).erased_base();
                                match &norm {
                                    Ty::TypeValue(Some(inner))
                                        if matches!(
                                            inner.as_ref(),
                                            Ty::SumSpec(_) | Ty::Unknown | Ty::Infer(_)
                                        ) => {}
                                    Ty::Never | Ty::Unknown | Ty::Infer(_) => {}
                                    _ => {
                                        self.error(
                                            Code::E0306,
                                            self.ast(local.ctx.file).expr(*body).span,
                                            "'type fn ... -> type sum' must return a '<sum { ... }>' type literal",
                                        );
                                    }
                                }
                                let mut checked_sealed_linear = false;
                                if params.is_empty()
                                    && let Some(id) = self.resolve(decl.name.span)
                                    && let Ty::Adt(adt) = self.adt(id, decl, Vec::new())
                                {
                                    let variants = self.sum_variants(&adt);
                                    self.adts.sum_variant_payloads.insert(id, variants);
                                    checked_sealed_linear = true;
                                    if decl.rep_vis.is_sealed()
                                        && !decl.is_linear
                                        && self
                                            .is_must_consume_ty(&local, &Ty::Adt(Arc::clone(&adt)))
                                    {
                                        self.error(
                                            Code::E0625,
                                            decl.name.span,
                                            "sealed sum containing a must-consume payload must be declared 'linear type sum'",
                                        );
                                    }
                                }
                                if !checked_sealed_linear
                                    && decl.rep_vis.is_sealed()
                                    && !decl.is_linear
                                    && self
                                        .type_fn_body_may_return_must_consume(&local, *body, true)
                                {
                                    self.error(
                                        Code::E0625,
                                        decl.name.span,
                                        "sealed sum containing a must-consume payload must be declared 'linear type sum'",
                                    );
                                }
                            }
                        }
                    }
                    TypeDefinition::BuiltinFunction(params, ret) => {
                        local.ctx.phase = Phase::TypeEval;
                        local.flags.checking_type_template = true;
                        self.validate_defaults(&local, params);
                        local.flags.allow_bare_type = true;
                        self.generic_env(&mut local, params);
                        match ret {
                            syntax::TypeFnReturn::Type(ret_ty_id) => {
                                let _ = self.type_expr(&mut local, *ret_ty_id);
                            }
                            syntax::TypeFnReturn::Nominal | syntax::TypeFnReturn::Sum => {
                                if let Some(id) = self.resolve(decl.name.span) {
                                    self.adts.dependent_adts.insert(id);
                                }
                            }
                        }
                        local.flags.allow_bare_type = false;
                    }
                    TypeDefinition::Unit => {
                        if let Some(id) = self.resolve(decl.name.span) {
                            self.adts.nominal_layouts.insert(id, Ty::Unit);
                        }
                    }
                    TypeDefinition::Sealed => {}
                }
            }
            StmtKind::Effect {
                operations,
                generics,
                ..
            } => {
                self.validate_defaults(env, generics);
                for &operation in operations {
                    self.statement(env, operation, false);
                }
            }
            StmtKind::EffectAlias { generics, .. } => self.validate_defaults(env, generics),
            StmtKind::ForeignUse { target, items, .. } => {
                let target_name = target
                    .iter()
                    .map(|seg| seg.value.as_str())
                    .collect::<Vec<_>>()
                    .join("/");
                for &decl_item in items {
                    self.check_decl_fn_item(env, &target_name, decl_item);
                }
            }
            StmtKind::Defer {
                body,
                guarded,
                target: explicit,
            } => {
                self.check_defer_stmt(env, *body);
                if *guarded && !env.flags.shadow {
                    // Use the union of potential consuming uses here. A branch
                    // that consumes another outer resource cannot be skipped
                    // just because the main resource was handed off.
                    let (consumed, _) = self.linear_captures(env, node.span, *body);
                    if consumed.len() == 1
                        && let Some(&target) = consumed.iter().next()
                    {
                        if let Some(name) = explicit
                            && self
                                .hir
                                .resolve(name.span)
                                .and_then(|resolution| resolution.definition())
                                != Some(target)
                        {
                            self.defer_targets.remove(&node.span);
                            self.error(
                                Code::E0625,
                                name.span,
                                format!(
                                    "defer? names '{}' but the cleanup consumes '{}'",
                                    name.value,
                                    self.hir.definition(target).name.value
                                ),
                            );
                        } else {
                            self.defer_targets.insert(node.span, target);
                        }
                    } else {
                        self.defer_targets.remove(&node.span);
                    }
                }
            }
            StmtKind::With(handlers) => {
                let answer = env.fn_ctx.expected_return.clone();
                for handler in handlers {
                    self.check_handler_arm(env, handler, answer.as_ref(), &[], (false, false));
                }
            }
            StmtKind::WithCall { call, binding } => {
                let (_, _, ret_ty) = self.check_with_call_stmt(env, node.span, *call, *binding);
                if ret_ty == Ty::Never {
                    return Ty::Never;
                }
            }
            StmtKind::ModuleForbids(_)
            | StmtKind::Import(_)
            | StmtKind::Macro(_)
            | StmtKind::Error => {}
        }
        Ty::Unit
    }

    fn check_decl_fn_item(&mut self, env: &mut Env, target_name: &str, item: StmtId) {
        #[derive(Clone, Copy)]
        struct DeclTargetCaps {
            is_c: bool,
            allows_async: bool,
            allows_shared_mut: bool,
            allows_callables: bool,
        }
        let caps = match target_name {
            "c" => DeclTargetCaps {
                is_c: true,
                allows_async: false,
                allows_shared_mut: false,
                allows_callables: true,
            },
            "py" => DeclTargetCaps {
                is_c: false,
                allows_async: true,
                allows_shared_mut: false,
                allows_callables: true,
            },
            _ => DeclTargetCaps {
                is_c: false,
                allows_async: true,
                allows_shared_mut: true,
                allows_callables: true,
            },
        };
        let node = self.ast(env.ctx.file).stmt(item);
        let StmtKind::Function(fun) = &node.value.kind else {
            return;
        };
        let sig = &fun.signature;
        let obl = &sig.obligations;
        let is_c_decl = caps.is_c;

        // 1. Only `@io` and (for targets supporting async) `@Ffi::Async` are allowed as positive effects.
        let mut has_io = false;
        let mut has_async = false;
        for eff in &obl.effects {
            if eff.segments.len() == 1 && eff.segments.first().is_some_and(|s| s.name.value == "io")
            {
                has_io = true;
            } else if self
                .resolve(eff.span)
                .is_some_and(|id| self.hir.is_ffi_async_effect(id))
            {
                if !caps.allows_async {
                    self.error(
                        Code::E0912,
                        eff.span,
                        format!("ffi({target_name}) function forbids '@Ffi::Async'"),
                    );
                } else {
                    has_async = true;
                }
            } else {
                self.error(
                    Code::E0912,
                    eff.span,
                    "ffi function only admits '@io' and '@Ffi::Async' effects",
                );
            }
        }
        if obl.open_effects || obl.open_state {
            self.error(
                Code::E0912,
                fun.name.span,
                "open effect or state annotations are prohibited on ffi functions",
            );
        }

        // 2. Forbid `via`, `&up(...)`, `^mut` where unsupported, and `ref`/`mut` on `@Ffi::Async`.
        for clause in &obl.state {
            if clause.kind == syntax::StateKind::Environment {
                self.error(
                    Code::E0912,
                    clause.span,
                    "'&up' clauses are prohibited on ffi functions",
                );
            }
        }
        if sig.result_mode == Mode::Via {
            self.error(
                Code::E0912,
                sig.result_mode_span.unwrap_or(sig.arrow_span),
                "'via' return mode is prohibited on ffi functions",
            );
        }
        if !caps.allows_shared_mut && sig.result_mode == Mode::Shared {
            self.error(
                Code::E0912,
                sig.result_mode_span.unwrap_or(sig.arrow_span),
                format!("ffi({target_name}) function forbids '^mut' shared return mode"),
            );
        }
        if has_async && matches!(sig.result_mode, Mode::Ref | Mode::Shared) {
            self.error(
                Code::E0912,
                sig.result_mode_span.unwrap_or(sig.arrow_span),
                "async ffi function cannot return a 'ref(...)' or '^mut(...)' root view",
            );
        }
        for param in &sig.params {
            if param.mode == Mode::Via {
                self.error(
                    Code::E0912,
                    param.mode_span.unwrap_or(fun.name.span),
                    "'via' parameter mode is prohibited on ffi functions",
                );
            }
            if !caps.allows_shared_mut && param.mode == Mode::Shared {
                self.error(
                    Code::E0912,
                    param.mode_span.unwrap_or(fun.name.span),
                    format!("ffi({target_name}) function forbids '^mut' shared parameters"),
                );
            }
            if has_async && matches!(param.mode, Mode::Ref | Mode::Mut) {
                self.error(
                    Code::E0912,
                    param.mode_span.unwrap_or(fun.name.span),
                    "async ffi function forbids call-scoped 'ref' and 'mut' parameters",
                );
            }
        }

        // 3. Run standard signature declaration, attribute spec, and type checks.
        self.statement(env, item, false);

        // 4. Post-declaration checks: `@io` vs `@no(io)`, `@no(panic)` soundness, and callable/ctl restrictions.
        if let Some(def_id) = self.resolve(fun.name.span) {
            let callable = self.declare_function(def_id);
            let forbids_io =
                callable.forbid_all_effects || callable.forbid_effects.iter().any(|e| e == "io");
            if !has_io && !forbids_io {
                self.error(
                    Code::E0912,
                    fun.name.span,
                    "ffi function must explicitly declare '@io' (or '@no(io)' for pure foreign helpers)",
                );
            }

            // Soundness guard: `@no(panic)` on an `ffi` function is valid ONLY when boundary
            // mismatches are surfaced via `!<T, Ffi::Fault>` / `!<T, Ffi::Error>`, OR when
            // every C return bit-pattern and `mut` out-parameter is total (cannot fail validation).
            if callable.forbids_behavior(syntax::ForbiddenBehavior::Panic) {
                let catches_boundary = self.returns_ffi_error_or_fault(&callable.result);
                if !catches_boundary {
                    let return_total =
                        is_c_decl && self.is_total_c_return(env, def_id, &callable.result);
                    let mut_params_total = callable.parameters.iter().all(|p| {
                        p.mode != Mode::Mut || self.is_total_c_type(env, &p.ty, &mut HashSet::new())
                    });
                    if !return_total || !mut_params_total {
                        self.error(
                            Code::E0912,
                            fun.name.span,
                            "ffi function with '@no(panic)' must return '!<T, Ffi::Fault>' (or '!<T, Ffi::Error>') or use only total unrefined C boundary types",
                        );
                    }
                }
            }

            let has_ctl_ty = |ty: &Ty| {
                any_ty(
                    ty,
                    &mut |part| matches!(part, Ty::Adt(adt) if self.hir.is_ctl_type(adt.definition)),
                )
            };
            let has_any_callable =
                |ty: &Ty| any_ty(ty, &mut |part| matches!(part, Ty::Callable(_)));
            for (idx, param) in callable.parameters.iter().enumerate() {
                let param_span = sig
                    .params
                    .get(idx)
                    .and_then(|p| p.name.as_ref().map(|n| n.span))
                    .unwrap_or(fun.name.span);
                if is_c_decl
                    && let Ty::Callable(cb) = self.normalize(&param.ty)
                    && cb.is_no_up()
                {
                    if cb.open_effects || !cb.effects.is_empty() || !cb.effect_vars.is_empty() {
                        self.error(
                            Code::E0912,
                            param_span,
                            "zero-capture C callback '&no(up)' must have an empty effect set (use '@no(Effect::Managed)')",
                        );
                    }
                    if !cb.forbids_behavior(syntax::ForbiddenBehavior::Gc)
                        || !cb.forbids_behavior(syntax::ForbiddenBehavior::Ctl)
                        || !cb.forbids_behavior(syntax::ForbiddenBehavior::Panic)
                    {
                        self.error(
                            Code::E0912,
                            param_span,
                            "zero-capture C callback '&no(up)' must declare '@no(Effect::Managed)' (forbidding gc, ctl, and panic)",
                        );
                    }
                    if cb.parameters.iter().any(|p| p.mode == Mode::Shared)
                        || cb.result_mode == Mode::Shared
                    {
                        self.error(
                            Code::E0912,
                            param_span,
                            "zero-capture C callback '&no(up)' forbids '^mut' shared modes",
                        );
                    }
                    continue;
                }
                if !caps.allows_callables && has_any_callable(&param.ty) {
                    self.error(
                        Code::E0912,
                        param_span,
                        format!("ffi({target_name}) does not support callable/closure parameters"),
                    );
                } else if has_ctl_ty(&param.ty) {
                    self.error(
                        Code::E0912,
                        param_span,
                        "Ctl<F> continuations cannot cross an ffi boundary",
                    );
                }
                if caps.allows_callables
                    && let Ty::Callable(cb) = self.normalize(&param.ty)
                {
                    if cb.is_unrestricted_open() {
                        self.error(
                            Code::E0912,
                            param_span,
                            "ffi callback parameters must not carry open ctl effects (use '@.. @no(ctl)' or closed direct effects)",
                        );
                    }
                    if cb.effects.iter().any(|eff| {
                        self.hir.effect_by_label(eff).is_some_and(|eid| {
                            self.hir.effect_has_ctl(eid) && !self.hir.is_ffi_async_effect(eid)
                        })
                    }) {
                        self.error(
                            Code::E0912,
                            param_span,
                            "ffi callback parameters cannot carry user ctl effects across a foreign stack frame",
                        );
                    }
                    if is_c_decl {
                        if !cb.forbids_behavior(syntax::ForbiddenBehavior::Panic) {
                            self.error(
                                Code::E0912,
                                param_span,
                                "ffi(c) callback parameter must declare '@no(panic)' (panics cannot unwind across C stack frames)",
                            );
                        }
                        if cb.effects.iter().any(|eff| {
                            self.hir
                                .effect_by_label(eff)
                                .is_some_and(|eid| self.hir.is_ffi_async_effect(eid))
                        }) {
                            self.error(
                                Code::E0912,
                                param_span,
                                "ffi(c) callback parameter forbids '@Ffi::Async'",
                            );
                        }
                        if cb.parameters.iter().any(|p| p.mode == Mode::Shared)
                            || cb.result_mode == Mode::Shared
                        {
                            self.error(
                                Code::E0912,
                                param_span,
                                "ffi(c) callback parameter forbids '^mut' shared modes",
                            );
                        }
                    }
                }
            }
            if (!caps.allows_callables || is_c_decl) && has_any_callable(&callable.result) {
                self.error(
                    Code::E0912,
                    sig.arrow_span,
                    format!("ffi({target_name}) does not support returning callables/closures"),
                );
            } else if has_ctl_ty(&callable.result) {
                self.error(
                    Code::E0912,
                    sig.arrow_span,
                    "Ctl<F> continuations cannot be returned from an ffi boundary",
                );
            }
        }
    }

    fn returns_ffi_error_or_fault(&self, result: &Ty) -> bool {
        let mut res = result;
        while let Ty::Refined(base, _) = res {
            res = base;
        }
        if let Ty::Adt(adt) = res
            && self.hir.std_type(adt.definition) == Some(lang_hir::StdType::Result)
            && let Some(GenericValue::Type(err_ty)) = adt.arguments.get(1)
        {
            let mut err = err_ty;
            while let Ty::Refined(base, _) = err {
                err = base;
            }
            matches!(
                err,
                Ty::Adt(err_adt)
                    if self.hir.is_ffi_error(err_adt.definition)
                        || self.hir.is_ffi_fault(err_adt.definition)
            )
        } else {
            false
        }
    }

    fn is_exact_c_int_range(lo: i128, hi: i128) -> bool {
        matches!(
            (lo, hi),
            (0, 255)
                | (-128, 127)
                | (0, 65535)
                | (-32768, 32767)
                | (0, 4_294_967_295)
                | (-2_147_483_648, 2_147_483_647)
                | (0, 18_446_744_073_709_551_615)
                | (-9_223_372_036_854_775_808, 9_223_372_036_854_775_807)
        )
    }

    fn is_total_c_return(&mut self, env: &Env, def_id: DefinitionId, ty: &Ty) -> bool {
        let has_exported_proofs = self
            .proofs
            .exported_return_proofs
            .get(&def_id)
            .is_some_and(|p| !p.is_empty());
        if !has_exported_proofs {
            return self.is_total_c_type(env, ty, &mut HashSet::new());
        }
        // Support fixed-width integer range returns (`-> U32`, `-> I32`, `-> U8`, etc.)
        // when no extra non-C-range refinement or `where ->` postcondition narrows them.
        if matches!(self.normalize(ty).erased_base(), Ty::Int)
            && let Some(proofs) = self.proofs.exported_return_proofs.get(&def_id)
        {
            use crate::solver::{ProofAtom, ProofPred};
            let is_subject = |a: &ProofAtom| -> bool {
                matches!(a, ProofAtom::Val(p) if p.param_idx == 0 && p.path.is_empty() && !p.is_entry)
            };
            let mut lo = i128::MIN;
            let mut hi = i128::MAX;
            let mut bounded = false;
            let mut has_extra = false;
            fn collect(
                pred: &ProofPred<ProofAtom>,
                is_subject: &dyn Fn(&ProofAtom) -> bool,
                lo: &mut i128,
                hi: &mut i128,
                bounded: &mut bool,
                has_extra: &mut bool,
            ) {
                match pred {
                    ProofPred::And(items) => {
                        for p in items {
                            collect(p, is_subject, lo, hi, bounded, has_extra);
                        }
                    }
                    ProofPred::DiffLe { lhs, rhs, bound } => {
                        if lhs.is_none() && rhs.as_ref().is_some_and(is_subject) {
                            *lo = (*lo).max(-*bound);
                            *bounded = true;
                        } else if lhs.as_ref().is_some_and(is_subject) && rhs.is_none() {
                            *hi = (*hi).min(*bound);
                            *bounded = true;
                        } else {
                            *has_extra = true;
                        }
                    }
                    _ => {
                        *has_extra = true;
                    }
                }
            }
            for ep in proofs {
                if !ep.is_payload {
                    if let Some(pred) = &ep.pred {
                        collect(
                            pred,
                            &is_subject,
                            &mut lo,
                            &mut hi,
                            &mut bounded,
                            &mut has_extra,
                        );
                    } else {
                        has_extra = true;
                    }
                }
            }
            return bounded && !has_extra && Self::is_exact_c_int_range(lo, hi);
        }
        false
    }

    fn is_total_c_type(&mut self, env: &Env, ty: &Ty, seen: &mut HashSet<DefinitionId>) -> bool {
        let ty = self.normalize(ty);
        match ty {
            // Strictly bit-valid C scalars only: `bool` is excluded because C bytes `2..=255`
            // are not valid Ril booleans; `U62`, sum tags, and refined floats (`Finite`/`NonNaN`)
            // are likewise excluded and require `!<T, Ffi::Fault>` or transactional rollback.
            Ty::Unit | Ty::F32 | Ty::F64 => true,
            Ty::Array(elem) => self.is_total_c_type(env, &elem.ty, seen),
            Ty::Refined(base, refs) => match base.as_ref() {
                Ty::Int => {
                    if let [
                        TypeRefinement::IntRange {
                            lo: Some(BoundExpr::Const(lo)),
                            hi: Some(BoundExpr::Const(hi)),
                            inclusive,
                        },
                    ] = refs.as_slice()
                    {
                        let eff_hi = if *inclusive { *hi } else { *hi - 1 };
                        Self::is_exact_c_int_range(*lo, eff_hi)
                    } else {
                        false
                    }
                }
                Ty::Array(elem) => {
                    refs.iter()
                        .all(|r| matches!(r, TypeRefinement::ArrayLen { .. }))
                        && self.is_total_c_type(env, &elem.ty, seen)
                }
                _ => false,
            },
            Ty::Record(fields, false) => fields
                .values()
                .all(|f| self.is_total_c_type(env, &f.ty, seen)),
            Ty::Adt(adt) => {
                if self.hir.is_sys_buffer(adt.definition) {
                    return adt.arguments.first().is_some_and(|arg| match arg {
                        GenericValue::Type(elem_ty) => self.is_total_c_type(env, elem_ty, seen),
                        _ => false,
                    });
                }
                if self.hir.is_ffi_handle(adt.definition)
                    || self.hir.is_ffi_owned_handle(adt.definition)
                    || self.has_type_invariants(adt.definition)
                {
                    return false;
                }
                if adt.kind == AdtKind::Nominal && seen.insert(adt.definition) {
                    let ok = self
                        .representation(env, &adt)
                        .is_some_and(|rep| self.is_total_c_type(env, &rep, seen));
                    seen.remove(&adt.definition);
                    ok
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    pub(crate) fn contains_opaque_ty(
        &mut self,
        env: &Env,
        ty: &Ty,
        seen: &mut HashSet<DefinitionId>,
    ) -> bool {
        let ty = self.normalize(ty);
        match ty {
            Ty::Refined(base, _) => self.contains_opaque_ty(env, &base, seen),
            Ty::Array(item) => self.contains_opaque_ty(env, &item.ty, seen),
            Ty::Tuple(items) => items
                .iter()
                .any(|item| self.contains_opaque_ty(env, &item.ty, seen)),
            Ty::Record(fields, _) => fields
                .values()
                .any(|f| self.contains_opaque_ty(env, &f.ty, seen)),
            Ty::Map(k, v) => {
                self.contains_opaque_ty(env, &k, seen) || self.contains_opaque_ty(env, &v.ty, seen)
            }
            Ty::Set(e) => self.contains_opaque_ty(env, &e, seen),
            Ty::Adt(adt) => {
                if self.is_opaque_def(adt.definition) {
                    return true;
                }
                if !seen.insert(adt.definition) {
                    return false;
                }
                let result = match adt.kind {
                    AdtKind::Sum => self
                        .sum_variants(&adt)
                        .values()
                        .flatten()
                        .any(|p| self.contains_opaque_ty(env, p, seen)),
                    AdtKind::Nominal => self
                        .representation(env, &adt)
                        .is_some_and(|rep| self.contains_opaque_ty(env, &rep, seen)),
                };
                seen.remove(&adt.definition);
                result
            }
            _ => false,
        }
    }

    #[inline(never)]
    fn check_defer_stmt(&mut self, env: &mut Env, expr: syntax::ExprId) {
        // Deferred cleanup executes at block/unwind exit after subsequent mutations;
        // wipe all live/var/confined facts before typechecking the defer body.
        let mut defer_env = Box::new(env.clone());
        defer_env
            .flow
            .refinements
            .options
            .retain(|p, _| !self.locals.live.contains(&p.root));
        defer_env.flow.refinements.dbm.forget_matching(|a| match a {
            crate::solver::Atom::Val(p) | crate::solver::Atom::Len(p) => {
                self.locals.live.contains(&p.root)
            }
            _ => false,
        });
        defer_env.flow.refinements.call_proofs.clear();
        defer_env.frame.recur_frame = None;
        defer_env.frame.clear_loop_invalidations();
        self.expect(&mut defer_env, expr, &Ty::Unit);
        self.repack_all_unpacked(
            &mut defer_env,
            self.ast(env.ctx.file).expr(expr).span,
            "mutable invariant must be restored before exiting defer block",
        );
        env.merge_effects_from(&defer_env);
        env.frame.active_defers.push(expr);
    }

    pub(crate) fn check_handler_arm(
        &mut self,
        env: &mut Env,
        handler: &syntax::Handler,
        answer_ty: Option<&Ty>,
        residual_effects: &[String],
        residual_open: (bool, bool),
    ) -> Option<Ty> {
        if let Some(operation) = self.resolve(handler.operation.span)
            && let Some(eff_def) = self.hir.operation_effect(operation)
        {
            let _ = self.check_effect_rep_accessible(env, eff_def, handler.operation.span);
            let op_is_ctl = self.hir.is_ctl_operation(operation);
            if handler.is_ctl != op_is_ctl {
                self.error(
                    Code::E0623,
                    handler.operation.span,
                    if op_is_ctl {
                        "ctl operation handler requires leading '@ctl'"
                    } else {
                        "direct fn operation handler cannot use '@ctl'"
                    },
                );
            }
            if op_is_ctl && env.ctx.phase != Phase::Runtime && !env.flags.shadow {
                self.error(
                    Code::E0810,
                    handler.operation.span,
                    "ctl effect handlers are prohibited in static evaluation",
                );
            }
            let mut expected = (*self.declare_function(operation)).clone();
            let bindings = self.operation_instance(env, operation, &handler.operation);
            for parameter in &mut expected.parameters {
                parameter.label = None;
                parameter.ty = substitute(&parameter.ty, &bindings);
            }
            let op_result = substitute(&expected.result, &bindings);
            expected.open_effects = true;
            expected.open_state = false;
            if !expected.state.contains(&crate::StateClause::Up) {
                expected.state.push(crate::StateClause::Up);
            }
            let op_file = self.hir.definition(operation).name.span.file;
            let is_inline_closure = matches!(
                self.ast(env.ctx.file).expr(handler.value).value,
                syntax::Expr::Closure { .. }
            );
            if !env.flags.shadow && is_inline_closure {
                self.proof_scratch.pending_handler_proofs = Some(super::PendingHandlerProofs {
                    op_id: operation,
                    op_file,
                    is_ctl: op_is_ctl,
                });
            }
            if op_is_ctl {
                let ans = answer_ty.cloned().unwrap_or_else(|| self.fresh());
                if !self.hir.is_abort_only_ctl_operation(operation) {
                    let k_params = if self.normalize(&op_result) == Ty::Unit {
                        Vec::new()
                    } else {
                        vec![crate::Parameter {
                            label: None,
                            mode: Mode::Plain,
                            ty: op_result,
                            optional: false,
                            is_meta: false,
                        }]
                    };
                    let norm_ans = self.normalize(&ans);
                    let k_result_mode = if self.is_non_writable_ty(env, &norm_ans) {
                        Mode::Plain
                    } else {
                        Mode::New
                    };
                    // Duality: any unconditional unary return proof on the ctl op becomes
                    // the parameter precondition of the linear continuation `k: ctl(...)`.
                    let k_preconditions: Vec<crate::proofs::ExportProof> = expected
                        .postconditions
                        .iter()
                        .filter(|p| {
                            !p.is_payload
                                && p.pred.as_ref().is_some_and(|pred| {
                                    !pred.any_atom(&mut |a| match a {
                                        crate::solver::ProofAtom::Val(pp)
                                        | crate::solver::ProofAtom::Len(pp) => pp.param_idx != 0,
                                        crate::solver::ProofAtom::Const(_)
                                        | crate::solver::ProofAtom::QuantElem
                                        | crate::solver::ProofAtom::QuantIdx => false,
                                    })
                                })
                        })
                        .cloned()
                        .collect();
                    let k_forbid_behaviors = if !residual_open.0 && residual_open.1 {
                        vec![syntax::ForbiddenBehavior::Ctl]
                    } else {
                        Vec::new()
                    };
                    let k_ty = self.ctl_adt(Ty::Callable(Arc::new(Callable {
                        is_linear: false,
                        is_with: false,
                        parameters: k_params,
                        result: ans.clone(),
                        result_mode: k_result_mode,
                        return_contained: Vec::new(),
                        effects: residual_effects.to_vec(),
                        effect_vars: Vec::new(),
                        effect_infers: Vec::new(),
                        open_effects: residual_open.0 || residual_open.1,
                        with_effects: Vec::new(),
                        with_effect_vars: Vec::new(),
                        forbid_behaviors: k_forbid_behaviors,
                        forbid_effects: Vec::new(),
                        forbid_all_effects: false,
                        explicit_behaviors: Vec::new(),
                        state: Vec::new(),
                        open_state: false,
                        preconditions: k_preconditions,
                        postconditions: Vec::new(),
                        proof_formals: Vec::new(),
                    })));
                    expected.postconditions.clear();
                    expected.parameters.push(crate::Parameter {
                        label: None,
                        mode: Mode::Plain,
                        ty: k_ty,
                        optional: false,
                        is_meta: false,
                    });
                }
                let abort_only = self.hir.is_abort_only_ctl_operation(operation);
                let expected_params = expected.parameters.len();
                let diag_count_before = self.diagnostics.len();
                expected.result = ans.clone();
                expected.result_mode = Mode::Via;
                let actual = self.expect(env, handler.value, &Ty::Callable(Arc::new(expected)));
                if abort_only
                    && let Ty::Callable(actual_fn) = self.normalize(&actual)
                    && actual_fn.parameters.len() == expected_params + 1
                {
                    for diag in self
                        .diagnostics
                        .get_mut(diag_count_before..)
                        .into_iter()
                        .flatten()
                    {
                        if diag.code == Some(Code::E0314) {
                            diag.push_help(
                                "abort-only `@ctl -> never` handlers cannot resume and omit the continuation parameter `k`",
                            );
                        }
                    }
                }
                self.proof_scratch.pending_handler_proofs = None;
                if !env.flags.shadow && !is_inline_closure {
                    self.verify_non_closure_handler_proofs(env, operation, handler.value, true);
                }
                if let Ty::Callable(c) = self.normalize(&actual) {
                    return Some(c.result.clone());
                }
                Some(ans)
            } else {
                expected.result = op_result;
                self.expect(env, handler.value, &Ty::Callable(Arc::new(expected)));
                self.proof_scratch.pending_handler_proofs = None;
                if !env.flags.shadow && !is_inline_closure {
                    self.verify_non_closure_handler_proofs(env, operation, handler.value, false);
                }
                None
            }
        } else if let Some(eff_def) = self.resolve(handler.operation.span)
            && matches!(
                self.hir.definition(eff_def).kind,
                DefinitionKind::Effect(_) | DefinitionKind::EffectAlias
            )
        {
            self.check_whole_effect_handler_arm(env, handler, eff_def);
            None
        } else {
            self.expr(env, handler.value, None);
            None
        }
    }

    fn check_whole_effect_handler_arm(
        &mut self,
        env: &mut Env,
        handler: &syntax::Handler,
        target_def: DefinitionId,
    ) {
        let target_name = self.hir.definition(target_def).name.value.clone();
        let leaves =
            self.expand_effect_target_leaves(env, &handler.operation, handler.operation.span, true);
        let eff_label = match leaves.as_slice() {
            [(_, lbl, _)] => lbl.clone(),
            _ => target_name.clone(),
        };
        self.effects
            .operation_effects
            .insert(handler.operation.span, eff_label.clone());
        if handler.is_ctl {
            self.error(
                Code::E0623,
                handler.operation.span,
                "whole-effect record handler cannot use '@ctl'; handle ctl operations individually with 'with @ctl Eff::op = ...'",
            );
        }
        for (leaf_def, _, _) in &leaves {
            if let Some(ctl_op) = self
                .hir
                .effect_operations(*leaf_def)
                .find(|&op_id| self.hir.is_ctl_operation(op_id))
            {
                let leaf_name = &self.hir.definition(*leaf_def).name.value;
                let op_name = &self.hir.definition(ctl_op).name.value;
                self.error(
                    Code::E0623,
                    handler.operation.span,
                    format!(
                        "effect '{leaf_name}' contains ctl operation '{op_name}' and cannot be handled with a record; handle ctl operations individually with 'with @ctl {leaf_name}::{op_name} = ...'"
                    ),
                );
            } else if self.hir.effect_is_ctl_header(*leaf_def) {
                let leaf_name = &self.hir.definition(*leaf_def).name.value;
                self.error(
                    Code::E0623,
                    handler.operation.span,
                    format!(
                        "effect '{leaf_name}' is declared '@ctl' and cannot be handled with a record"
                    ),
                );
            }
        }

        let mut expected_ops: Vec<(DefinitionId, String, Callable)> = Vec::new();
        let mut recorded_ops = Vec::new();
        let mut seen_op_names: std::collections::HashSet<String> = std::collections::HashSet::new();
        let mut leaf_labels = Vec::with_capacity(leaves.len());
        for (leaf_def, leaf_label, leaf_inst) in leaves {
            leaf_labels.push(leaf_label.clone());
            let op_ids: Vec<DefinitionId> = self.hir.effect_operations(leaf_def).collect();
            for op_id in op_ids {
                let op_name = self.hir.definition(op_id).name.value.clone();
                if !seen_op_names.insert(op_name.clone()) {
                    self.error(
                        Code::E0622,
                        handler.operation.span,
                        format!(
                            "effect target '{target_name}' contains conflicting operation name '{op_name}'"
                        ),
                    );
                    continue;
                }
                let mut expected = (*self.declare_function(op_id)).clone();
                for parameter in &mut expected.parameters {
                    parameter.label = None;
                    parameter.ty = substitute(&parameter.ty, &leaf_inst.bindings);
                }
                expected.result = substitute(&expected.result, &leaf_inst.bindings);
                expected.open_effects = true;
                expected.open_state = false;
                if !expected.state.contains(&crate::StateClause::Up) {
                    expected.state.push(crate::StateClause::Up);
                }

                recorded_ops.push(crate::program::EffectHandlerOp {
                    operation: op_id,
                    field: op_name.clone(),
                    effect_label: leaf_label.clone(),
                    instance: leaf_inst.clone(),
                });
                expected_ops.push((op_id, op_name, expected));
            }
        }
        self.effects
            .effect_handler_ops
            .insert(handler.operation.span, recorded_ops);
        self.effects
            .effect_handler_labels
            .insert(handler.operation.span, leaf_labels);

        let rhs_span = self.ast(env.ctx.file).expr(handler.value).span;
        let is_inline_record = matches!(
            self.ast(env.ctx.file).expr(handler.value).value,
            syntax::Expr::Record { name: None, .. }
        );
        let expected_fields: std::collections::BTreeMap<String, crate::Member> = expected_ops
            .iter()
            .map(|(_, op_name, sig)| {
                (
                    op_name.clone(),
                    crate::Member {
                        mode: crate::MemberMode {
                            variable: false,
                            mode: Mode::Via,
                        },
                        ty: Ty::Callable(Arc::new(sig.clone())),
                    },
                )
            })
            .collect();
        let expected_record = Ty::Record(expected_fields, true);
        let actual = self.expr(env, handler.value, Some(&expected_record));
        let mut norm = self.normalize(&actual);
        while let Ty::Refined(inner, _) = norm {
            norm = self.normalize(&inner);
        }
        match &norm {
            Ty::Unknown | Ty::Never => {}
            Ty::Record(fields, _) => {
                for (_, op_name, expected_op) in &expected_ops {
                    if let Some(member) = fields.get(op_name) {
                        if !is_inline_record {
                            let exp_ty = Ty::Callable(Arc::new(expected_op.clone()));
                            self.require(env, rhs_span, &member.ty, &exp_ty);
                        }
                    } else {
                        self.error(
                            Code::E0307,
                            rhs_span,
                            format!(
                                "handler record for effect '{}' is missing operation '{}'",
                                eff_label, op_name
                            ),
                        );
                    }
                }
            }
            Ty::Adt(adt) if adt.kind == crate::AdtKind::Nominal => {
                self.error(
                    Code::E0301,
                    rhs_span,
                    format!(
                        "expected a handler record for effect '{}', found nominal '{}'; unwrap with '._'",
                        eff_label,
                        norm.display(self.hir)
                    ),
                );
            }
            _ => {
                self.error(
                    Code::E0301,
                    rhs_span,
                    format!(
                        "expected a handler record for effect '{}', found {}",
                        eff_label,
                        norm.display(self.hir)
                    ),
                );
            }
        }
    }

    pub(crate) fn metadata(
        &mut self,
        env: &Env,
        expression: syntax::ExprId,
    ) -> Option<(Ty, Value)> {
        let span = self.ast(env.ctx.file).expr(expression).span;
        if !self.guards.active_metadata.insert(span) {
            self.error(Code::E0811, span, "recursive metadata evaluation");
            return None;
        }
        let mut local = env.clone();
        local.ctx.phase = Phase::MetaValue;
        let ty = self.expr(&mut local, expression, None);
        let ty = self.normalize(&ty);
        let invalid = any_ty(&ty, &mut |part| matches!(part, Ty::Callable(_)));
        let result = if ty.contains_fragment() {
            self.error(Code::E0816, span, "metadata cannot contain a code fragment");
            None
        } else if ty.contains_type_value() {
            self.error(Code::E0816, span, "type value in metadata");
            None
        } else if invalid {
            self.error(Code::E0816, span, "invalid static metadata value");
            None
        } else {
            self.eval_root(&local, expression, true)
                .map(|value| (ty, value))
        };
        self.guards.active_metadata.remove(&span);
        result
    }

    fn is_valid_c_interrupt_symbol(sym: &str) -> bool {
        const C_KEYWORDS: &[&str] = &[
            "auto",
            "leave",
            "case",
            "char",
            "const",
            "onward",
            "default",
            "do",
            "double",
            "else",
            "enum",
            "extern",
            "float",
            "per",
            "goto",
            "if",
            "inline",
            "int",
            "long",
            "register",
            "restrict",
            "return",
            "short",
            "signed",
            "sizeof",
            "static",
            "struct",
            "switch",
            "typedef",
            "union",
            "unsigned",
            "void",
            "volatile",
            "while",
            "_Alignas",
            "_Alignof",
            "_Atomic",
            "_Bool",
            "_Complex",
            "_Generic",
            "_Imaginary",
            "_Noreturn",
            "_Static_assert",
            "_Thread_local",
            "main",
        ];
        if sym.is_empty() || C_KEYWORDS.contains(&sym) {
            return false;
        }
        let mut chars = sym.chars();
        let Some(first) = chars.next() else {
            return false;
        };
        if !(first.is_ascii_alphabetic() || first == '_') {
            return false;
        }
        chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
    }

    fn check_interrupt_attr(
        &mut self,
        env: &Env,
        attrs: &[syntax::ExprId],
        fun: &syntax::Function,
    ) {
        for &attribute in attrs {
            let Some((ty, val)) = self.metadata(env, attribute) else {
                continue;
            };
            let attr_span = self.ast(env.ctx.file).expr(attribute).span;
            let Ty::Adt(attr_adt) = self.normalize(&ty) else {
                continue;
            };
            if self.hir.std_type(attr_adt.definition) != Some(lang_hir::StdType::SysInterrupt) {
                continue;
            }
            let Value::Str(sym) = val else {
                self.error(
                    Code::E0708,
                    attr_span,
                    "Sys::Interrupt requires a string symbol name",
                );
                continue;
            };
            if !Self::is_valid_c_interrupt_symbol(&sym) {
                self.error(
                    Code::E0708,
                    attr_span,
                    format!(
                        "Sys::Interrupt symbol '{sym}' must be a valid C identifier and cannot be a C keyword or 'main'"
                    ),
                );
                continue;
            }
            if env.fn_ctx.return_scope.is_some() {
                self.error(
                    Code::E0708,
                    attr_span,
                    "Sys::Interrupt is only allowed on module-level or sub-level functions",
                );
                continue;
            }
            if fun.is_meta || !fun.generics.is_empty() || !fun.signature.params.is_empty() {
                self.error(
                    Code::E0708,
                    attr_span,
                    "Sys::Interrupt function must be non-meta, non-generic, and take zero parameters",
                );
                continue;
            }
            let Some(def_id) = self.resolve(fun.name.span) else {
                continue;
            };
            if let Some(callable) = self.callables.get(&def_id).cloned() {
                let norm_res = self.normalize(&callable.result);
                if norm_res != Ty::Unit {
                    self.error(
                        Code::E0708,
                        fun.name.span,
                        "Sys::Interrupt function must return '()'",
                    );
                    continue;
                }
                let has_forbidden_eff = callable.open_effects
                    || !callable.effect_vars.is_empty()
                    || callable
                        .effects
                        .iter()
                        .any(|e| e != "io" && !e.ends_with("::Sync"));
                if has_forbidden_eff {
                    self.error(
                        Code::E0708,
                        fun.name.span,
                        "Sys::Interrupt function may only declare '@io' and '@Sync' effects (no user effects or open '@..')",
                    );
                    continue;
                }
            }
            if !self.interrupt_symbols.insert(sym.clone()) {
                self.error(
                    Code::E0708,
                    attr_span,
                    format!("duplicate Sys::Interrupt symbol '{sym}'"),
                );
                continue;
            }
            self.interrupt_fns.insert(def_id, sym);
        }
    }

    #[inline(never)]
    pub(crate) fn check_attr_specs(
        &mut self,
        env: &Env,
        attrs: &[syntax::ExprId],
        target_tag: Option<&str>,
    ) {
        self.check_attr_specs_with_params(env, attrs, target_tag, None);
    }

    #[inline(never)]
    fn check_attr_specs_with_params(
        &mut self,
        env: &Env,
        attrs: &[syntax::ExprId],
        target_tag: Option<&str>,
        decl_type_params: Option<&[DefinitionId]>,
    ) {
        let mut seen_unique: HashSet<DefinitionId> = HashSet::new();
        for &attribute in attrs {
            let Some((ty, val)) = self.metadata(env, attribute) else {
                continue;
            };
            let attr_span = self.ast(env.ctx.file).expr(attribute).span;
            let Ty::Adt(attr_adt) = self.normalize(&ty) else {
                continue;
            };
            match self.hir.std_type(attr_adt.definition) {
                Some(lang_hir::StdType::MetaOwns) => {
                    let valid = attr_adt.arguments.first().is_some_and(|arg| match arg {
                        GenericValue::Type(arg_ty) => match self.normalize(arg_ty) {
                            Ty::Param(pid) => {
                                decl_type_params.is_some_and(|params| params.contains(&pid))
                            }
                            _ => false,
                        },
                        _ => false,
                    });
                    if !valid {
                        self.error(
                            Code::E0708,
                            attr_span,
                            "Meta::Owns<T> requires a generic type parameter of this type declaration",
                        );
                    }
                }
                Some(lang_hir::StdType::PlatformTargets) => {
                    if let Value::Array(items) = &val {
                        for item in items.iter() {
                            if let Value::Str(pattern) = item.as_ref()
                                && !lang_source::target::CompileTarget::is_known_target_pattern(
                                    pattern,
                                )
                            {
                                self.error(
                                    Code::E0911,
                                    attr_span,
                                    format!("unknown target '{pattern}' in Platform::Targets"),
                                );
                            }
                        }
                    }
                }
                _ => {}
            }
            let attr_def = self.hir.definition(attr_adt.definition);
            let Some(attr_stmt_id) = attr_def.stmt else {
                continue;
            };
            let attr_file = attr_def.name.span.file;
            if attr_file == lang_source::span::FileId::BUILTIN {
                continue;
            }
            let spec_exprs: Vec<syntax::ExprId> =
                self.ast(attr_file).stmt(attr_stmt_id).value.attrs.clone();
            if spec_exprs.is_empty() {
                continue;
            }
            let spec_env = Env::new(attr_file, attr_def.scope);
            for spec_expr in spec_exprs {
                let Some((spec_ty, spec_val)) = self.metadata(&spec_env, spec_expr) else {
                    continue;
                };
                let Ty::Adt(spec_adt) = self.normalize(&spec_ty) else {
                    continue;
                };
                if self.hir.std_type(spec_adt.definition) != Some(lang_hir::StdType::AttrSpec) {
                    continue;
                }
                if let Value::Record(fields) = spec_val {
                    if let Some(target_tag) = target_tag
                        && let Some(Value::Array(targets)) = fields.get("targets")
                        && !targets.is_empty()
                    {
                        let allowed = targets.iter().any(
                            |t| matches!(t.as_ref(), Value::Tag(name, _) if name.as_str() == target_tag),
                        );
                        if !allowed {
                            self.error(
                                Code::E0708,
                                attr_span,
                                format!(
                                    "attribute '{}' is not allowed on {} declarations",
                                    attr_def.name.value, target_tag
                                ),
                            );
                        }
                    }
                    if matches!(fields.get("unique"), Some(Value::Bool(true)))
                        && !seen_unique.insert(attr_adt.definition)
                    {
                        self.error(
                            Code::E0708,
                            attr_span,
                            format!("duplicate unique attribute '{}'", attr_def.name.value),
                        );
                    }
                }
            }
        }
    }

    pub(crate) fn is_zero_capture_fn(&self, id: DefinitionId) -> bool {
        if self.hir.is_module_level_fn(id) {
            return true;
        }
        let def = self.hir.definition(id);
        def.stmt.is_some_and(|stmt_id| {
            let fn_span = self.ast(def.name.span.file).stmt(stmt_id).span;
            !self.hir.references_within(fn_span).any(|(_, ref_id)| {
                let rdef = self.hir.definition(ref_id);
                rdef.kind == DefinitionKind::Local
                    && !(rdef.name.span.file == fn_span.file
                        && rdef.name.span.start >= fn_span.start
                        && rdef.name.span.end <= fn_span.end)
            })
        })
    }

    pub(crate) fn def_type(
        &mut self,
        env: &mut Env,
        id: DefinitionId,
        span: Span,
        expected: Option<&Ty>,
        callee: bool,
    ) -> Ty {
        let expected_wants_detach = expected.is_some_and(|t| {
            matches!(
                self.normalize(t).base_ty(),
                Ty::Callable(c) if c.is_no_up() || c.is_detach()
            )
        });
        let def = self.hir.definition(id);
        match def.kind {
            DefinitionKind::Function => {
                let mut call = self.declare_function(id);
                if !callee && self.hir.is_with_fn(id) {
                    self.error(
                        Code::E0624,
                        span,
                        format!(
                            "'with fn {}' cannot be used as a value; invoke it in a 'with' statement",
                            self.hir.definition(id).name.value
                        ),
                    );
                } else if !callee && self.is_meta_fn(id) && env.ctx.phase == Phase::Runtime {
                    self.error(
                        Code::E0810,
                        span,
                        "a static function cannot be used as a runtime value",
                    );
                } else if !callee && call.parameters.iter().any(|parameter| parameter.is_meta) {
                    self.error(
                        Code::E0810,
                        span,
                        "a function with static parameters must be called directly",
                    );
                } else if !callee && call.has_open_effect_param() {
                    call = Arc::new(self.desugar_open_effect_callable(&call));
                }
                if expected_wants_detach
                    && !callee
                    && !call.has_live_state()
                    && !call.is_no_up()
                    && !call.is_detach()
                    && self.is_zero_capture_fn(id)
                {
                    let mut with_no_up = (*call).clone();
                    with_no_up.state.push(crate::StateClause::NoUp);
                    return Ty::Callable(Arc::new(with_no_up));
                }
                Ty::Callable(call)
            }
            DefinitionKind::Local | DefinitionKind::Generic => {
                if let Some(GenericValue::Type(ty)) = env.generics.values.get(&id) {
                    return ty.clone();
                }
                if def.kind == DefinitionKind::Local
                    && env.ctx.phase != Phase::Runtime
                    && !env.flags.shadow
                    && let Some(boundary) = env.flags.static_boundary
                    && !self.staging.meta_parameters.contains(&id)
                    && !env.generics.values.contains_key(&id)
                    && (def.name.span.file != boundary.file
                        || def.name.span.start < boundary.start
                        || def.name.span.end > boundary.end)
                {
                    self.error(
                        Code::E0814,
                        span,
                        "compile-time expression cannot reference an outer runtime local",
                    );
                }
                let ty = self.bindings.get(&id).cloned().unwrap_or(Ty::Unknown);
                if self.guards.schemes.contains(&id) {
                    self.instantiate(&ty)
                } else {
                    ty
                }
            }
            DefinitionKind::Constant => {
                if let Some(ty) = self.bindings.get(&id) {
                    return ty.clone();
                }
                let Some(stmt) = def.stmt else {
                    return Ty::Unknown;
                };
                if !self.guards.constants.insert(id) {
                    self.error(Code::E0207, span, "recursive initialization");
                    return Ty::Unknown;
                }
                let infer_mark = self.pending_infer_checks.len();
                self.statement(&mut Env::new(def.name.span.file, def.scope), stmt, false);
                self.drain_pending_infer_checks(infer_mark);
                self.guards.constants.remove(&id);
                self.bindings.get(&id).cloned().unwrap_or(Ty::Unknown)
            }
            DefinitionKind::Variant(_) => self.variant(env, id, None, None, span),
            DefinitionKind::Type | DefinitionKind::Sum(_) if callee => Ty::Unknown,
            DefinitionKind::Type | DefinitionKind::Sum(_) => {
                if let Some(stmt) = def.stmt
                    && let StmtKind::Type(decl) =
                        &self.ast(def.name.span.file).stmt(stmt).value.kind
                    && self.hir.unit_constructor(id)
                {
                    return self.adt(id, decl, Vec::new());
                }
                self.error(
                    Code::E0319,
                    span,
                    "bare type in value expression; use 'Name::(...)' or a closure",
                );
                Ty::Unknown
            }
            DefinitionKind::Primitive(_) => {
                if let Some(stmt) = def.stmt
                    && matches!(
                        self.ast(def.name.span.file).stmt(stmt).value.kind,
                        StmtKind::Function(_)
                    )
                {
                    let mut call = self.declare_function(id);
                    if !callee
                        && matches!(
                            self.hir.intrinsic(id),
                            Some(lang_hir::Intrinsic::ResumeCtl | lang_hir::Intrinsic::UnwindCtl)
                        )
                    {
                        self.error(
                            Code::E0534,
                            span,
                            "Ctl::resume and Ctl::unwind cannot be used as first-class callables; call directly or wrap in a closure",
                        );
                    } else if !callee
                        && self
                            .hir
                            .intrinsic(id)
                            .is_some_and(lang_hir::Intrinsic::is_structured_join)
                    {
                        self.error(
                            Code::E0534, span,
                            "a structured join needs a direct call or pipeline to check its branches",
                        );
                    } else if !callee && self.is_meta_fn(id) {
                        self.error(
                            Code::E0810,
                            span,
                            "meta fn requires direct saturated application",
                        );
                    } else if !callee && call.has_open_effect_param() {
                        call = Arc::new(self.desugar_open_effect_callable(&call));
                    }
                    if expected_wants_detach
                        && !callee
                        && !call.has_live_state()
                        && !call.is_no_up()
                        && !call.is_detach()
                    {
                        let mut with_no_up = (*call).clone();
                        with_no_up.state.push(crate::StateClause::NoUp);
                        return Ty::Callable(Arc::new(with_no_up));
                    }
                    return Ty::Callable(call);
                }
                self.primitive_type(env, &def.name.value, span, callee)
            }
            DefinitionKind::Namespace(_)
            | DefinitionKind::Effect(_)
            | DefinitionKind::EffectAlias => {
                self.error(Code::E0319, span, "namespace cannot be used as a value");
                Ty::Unknown
            }
        }
    }

    fn desugar_open_effect_callable(&mut self, call: &Callable) -> Callable {
        fn rewrite_ty(checker: &mut Checker<'_>, ty: &Ty, extra_infers: &mut Vec<usize>) -> Ty {
            match ty {
                Ty::Callable(cb) if cb.open_effects => {
                    let eid = checker.fresh_effect();
                    extra_infers.push(eid);
                    let mut next = (**cb).clone();
                    next.open_effects = false;
                    next.effect_infers.push(eid);
                    Ty::Callable(Arc::new(next))
                }
                Ty::Refined(base, refs) => Ty::Refined(
                    Box::new(rewrite_ty(checker, base, extra_infers)),
                    refs.clone(),
                ),
                Ty::Tuple(items) => Ty::Tuple(
                    items
                        .iter()
                        .map(|m| crate::Member {
                            ty: rewrite_ty(checker, &m.ty, extra_infers),
                            ..m.clone()
                        })
                        .collect(),
                ),
                Ty::Array(m) => Ty::Array(Box::new(crate::Member {
                    ty: rewrite_ty(checker, &m.ty, extra_infers),
                    ..(**m).clone()
                })),
                Ty::Record(fields, open) => Ty::Record(
                    fields
                        .iter()
                        .map(|(k, m)| {
                            (
                                k.clone(),
                                crate::Member {
                                    ty: rewrite_ty(checker, &m.ty, extra_infers),
                                    ..m.clone()
                                },
                            )
                        })
                        .collect(),
                    *open,
                ),
                Ty::Adt(adt) => Ty::Adt(Arc::new(crate::Adt {
                    arguments: adt
                        .arguments
                        .iter()
                        .map(|a| match a {
                            GenericValue::Type(t) => {
                                GenericValue::Type(rewrite_ty(checker, t, extra_infers))
                            }
                            other => other.clone(),
                        })
                        .collect(),
                    ..(**adt).clone()
                })),
                other => other.clone(),
            }
        }
        let mut next = call.clone();
        let mut extra_infers = Vec::new();
        for param in &mut next.parameters {
            param.ty = rewrite_ty(self, &param.ty, &mut extra_infers);
        }
        next.effect_infers.extend(extra_infers);
        next
    }

    pub(crate) fn collect_pattern_defs(
        &self,
        env: &Env,
        pattern: syntax::PatternId,
        out: &mut Vec<DefinitionId>,
    ) {
        let ast = self.ast(env.ctx.file);
        match &ast.pattern(pattern).value {
            syntax::Pattern::Binding(_, name) | syntax::Pattern::Rest(Some(name)) => {
                if let Some(id) = self.resolve(name.span) {
                    out.push(id);
                }
            }
            syntax::Pattern::Tuple(items)
            | syntax::Pattern::Or(items)
            | syntax::Pattern::Slice {
                elements: items, ..
            }
            | syntax::Pattern::Wrap(_, items) => {
                for &item in items {
                    self.collect_pattern_defs(env, item, out);
                }
            }
            syntax::Pattern::DynamicConstructor {
                payload: Some(p), ..
            } => {
                self.collect_pattern_defs(env, *p, out);
            }
            syntax::Pattern::Constructor(_, Some(items)) => {
                for &item in items {
                    self.collect_pattern_defs(env, item, out);
                }
            }
            syntax::Pattern::Record { fields, rest } => {
                for field in fields {
                    if let Some(pat) = field.pattern {
                        self.collect_pattern_defs(env, pat, out);
                    } else if let Some(id) = self.resolve(field.name.span) {
                        out.push(id);
                    }
                }
                if let Some(rest_name) = rest.binding()
                    && let Some(id) = self.resolve(rest_name.span)
                {
                    out.push(id);
                }
            }
            syntax::Pattern::Subset { binding, .. }
            | syntax::Pattern::Typed {
                pattern: binding, ..
            } => {
                self.collect_pattern_defs(env, *binding, out);
            }
            _ => {}
        }
    }

    fn instantiate(&mut self, ty: &Ty) -> Ty {
        let mut variables = HashMap::new();
        let ty = self.normalize(ty);
        transform(&ty, &mut |value| match value {
            Ty::Infer(id) => Some(variables.entry(*id).or_insert_with(|| self.fresh()).clone()),
            _ => None,
        })
    }

    pub(crate) fn is_meta_fn(&self, id: DefinitionId) -> bool {
        let def = self.hir.definition(id);
        def.stmt.is_some_and(|stmt| {
            matches!(&self.ast(def.name.span.file).stmt(stmt).value.kind, StmtKind::Function(fun) if fun.is_meta)
        })
    }

    pub(crate) fn ty_depends_on_static_eval(
        &self,
        file: lang_source::span::FileId,
        ty_id: syntax::TypeId,
        seen_aliases: &mut HashSet<DefinitionId>,
    ) -> bool {
        let ast = self.ast(file);
        match &ast.ty(ty_id).value {
            syntax::Type::Project { .. }
            | syntax::Type::Raw(_)
            | syntax::Type::Mapped { .. }
            | syntax::Type::MappedTuple { .. }
            | syntax::Type::StaticExpr(_) => true,
            syntax::Type::Named(path) => {
                if let Some(id) = self.resolve(path.span) {
                    if self.adts.dependent_adts.contains(&id) {
                        return true;
                    }
                    let def = self.hir.definition(id);
                    if def.kind == DefinitionKind::Local {
                        return true;
                    }
                    if let Some(stmt) = def.stmt
                        && let StmtKind::Type(decl) =
                            &self.ast(def.name.span.file).stmt(stmt).value.kind
                    {
                        match &decl.definition {
                            TypeDefinition::Function(..) | TypeDefinition::BuiltinFunction(..) => {
                                return true;
                            }
                            TypeDefinition::Data(alias_body)
                                if decl.kind == syntax::TypeKind::Alias
                                    && seen_aliases.insert(id) =>
                            {
                                let dep = self.ty_depends_on_static_eval(
                                    def.name.span.file,
                                    *alias_body,
                                    seen_aliases,
                                );
                                seen_aliases.remove(&id);
                                if dep {
                                    return true;
                                }
                            }
                            _ => {}
                        }
                    }
                }
                path.segments.iter().any(|seg| {
                    seg.arguments.iter().any(|arg| match arg {
                        syntax::GenericArg::Type(t) => {
                            self.ty_depends_on_static_eval(file, *t, seen_aliases)
                        }
                        _ => false,
                    })
                })
            }
            syntax::Type::Tuple(items) => items
                .iter()
                .any(|(_, t)| self.ty_depends_on_static_eval(file, *t, seen_aliases)),
            syntax::Type::Array(_, elem) | syntax::Type::Option(elem) => {
                self.ty_depends_on_static_eval(file, *elem, seen_aliases)
            }
            syntax::Type::SizedArray { elem, .. } => {
                self.ty_depends_on_static_eval(file, *elem, seen_aliases)
            }
            syntax::Type::Map(k, _, v) | syntax::Type::Result(k, v) => {
                self.ty_depends_on_static_eval(file, *k, seen_aliases)
                    || self.ty_depends_on_static_eval(file, *v, seen_aliases)
            }
            syntax::Type::Record { fields, tail } => {
                matches!(tail, Some(syntax::FieldTail::Named(_)))
                    || fields
                        .iter()
                        .any(|f| self.ty_depends_on_static_eval(file, f.ty, seen_aliases))
            }
            syntax::Type::Callable(sig) => {
                sig.params.iter().any(|p| {
                    p.ty.is_some_and(|t| self.ty_depends_on_static_eval(file, t, seen_aliases))
                }) || sig
                    .result
                    .is_some_and(|t| self.ty_depends_on_static_eval(file, t, seen_aliases))
            }
            syntax::Type::TypeFn { params, result, .. } => {
                params
                    .iter()
                    .any(|&t| self.ty_depends_on_static_eval(file, t, seen_aliases))
                    || self.ty_depends_on_static_eval(file, *result, seen_aliases)
            }
            syntax::Type::TypeValue(Some(inner)) => {
                self.ty_depends_on_static_eval(file, *inner, seen_aliases)
            }
            syntax::Type::TypeSet(items) => items
                .iter()
                .any(|&t| self.ty_depends_on_static_eval(file, t, seen_aliases)),
            syntax::Type::Refined(base, preds) => {
                !preds.is_empty()
                    || base.is_some_and(|t| self.ty_depends_on_static_eval(file, t, seen_aliases))
            }
            _ => false,
        }
    }

    fn type_fn_body_may_return_must_consume(
        &mut self,
        env: &Env,
        expr_id: syntax::ExprId,
        is_sum: bool,
    ) -> bool {
        let node = self.ast(env.ctx.file).expr(expr_id).clone();
        if let Some(ty) = self.types.get(&node.span).cloned() {
            let norm = self.normalize(&ty).erased_base();
            if let Ty::TypeValue(Some(inner)) = &norm {
                let hit = if is_sum {
                    if let Ty::SumSpec(spec) = inner.as_ref() {
                        spec.values()
                            .flatten()
                            .any(|m| self.is_must_consume_ty(env, &m.ty))
                    } else {
                        false
                    }
                } else {
                    self.is_must_consume_ty(env, inner)
                };
                if hit {
                    return true;
                }
            }
        }
        match &node.value {
            syntax::Expr::Block { statements, .. } => {
                let mut exprs = Vec::new();
                for &stmt_id in statements {
                    if let StmtKind::Expr(e) = self.ast(env.ctx.file).stmt(stmt_id).value.kind
                        && matches!(
                            self.ast(env.ctx.file).expr(e).value,
                            syntax::Expr::Transfer { .. }
                        )
                    {
                        exprs.push(e);
                    }
                }
                for e in exprs {
                    if self.type_fn_body_may_return_must_consume(env, e, is_sum) {
                        return true;
                    }
                }
                let last_expr = statements.last().and_then(|&last| {
                    if let StmtKind::Expr(e) = self.ast(env.ctx.file).stmt(last).value.kind {
                        Some(e)
                    } else {
                        None
                    }
                });
                last_expr.is_some_and(|e| self.type_fn_body_may_return_must_consume(env, e, is_sum))
            }
            syntax::Expr::Transfer {
                value: Some(inner), ..
            } => self.type_fn_body_may_return_must_consume(env, *inner, is_sum),
            syntax::Expr::If { yes, no, .. } => {
                self.type_fn_body_may_return_must_consume(env, *yes, is_sum)
                    || no.is_some_and(|e| self.type_fn_body_may_return_must_consume(env, e, is_sum))
            }
            syntax::Expr::Match { arms, .. } => {
                let mut bodies = Vec::new();
                for arm in arms {
                    arm.for_each_case(&mut |_, _, body| bodies.push(body));
                }
                bodies
                    .into_iter()
                    .any(|body| self.type_fn_body_may_return_must_consume(env, body, is_sum))
            }
            syntax::Expr::GuardMatch { arms, .. } => arms.iter().any(|arm| {
                let body = match arm {
                    syntax::GuardArm::Wildcard(b) | syntax::GuardArm::Cond { body: b, .. } => *b,
                };
                self.type_fn_body_may_return_must_consume(env, body, is_sum)
            }),
            _ => false,
        }
    }
}
