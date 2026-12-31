use super::super::*;

impl Analyzer<'_> {
    pub(in crate::check) fn finish_function(
        &mut self,
        facts: &BTreeSet<Fact>,
        fun: &DefinitionCheck,
    ) -> Summary {
        let mut summary = Summary {
            return_sources: fun.return_sources.clone(),
            return_allocations: Datum::return_allocations(&fun.returns),
            constructs: fun.returned_new,
            nonreturning: !fun.normal_exit,
            invocations: self
                .invocation_summaries
                .remove(&fun.owner)
                .into_iter()
                .flatten()
                .collect(),
            mode_calls: self
                .mode_call_summaries
                .remove(&fun.owner)
                .into_iter()
                .flatten()
                .collect(),
            callback_returns: fun
                .returns
                .iter()
                .flat_map(|value| self.callback_return_contracts(&fun.formals, value))
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect(),
            storage_updates: self.storage_contracts(fun),
            snapshot_inputs: self.snapshots.inputs(fun.owner, &fun.formals),
            region_to_return: fun.region_to_return.clone(),
            returns_caller_alloc: fun.returns_caller_alloc,
            ..Summary::default()
        };
        self.publish_snapshot_contract(fun, &mut summary);
        let mut up = BTreeSet::new();
        let mut used_effect_vars = BTreeSet::new();
        let mut used_open_effect = false;
        let mut used_direct_open_effect = false;
        for fact in facts.iter().filter(|fact| fact.owner == fun.owner) {
            match &fact.obligation {
                Obligation::Write(span) => {
                    if let Some(param) = fun.formals.iter().position(|decl| *decl == Some(*span))
                        && fun
                            .declared
                            .parameters
                            .get(param)
                            .is_some_and(|formal| formal.mode != Mode::New)
                    {
                        summary.writes.push(param);
                    }
                }
                Obligation::WriteExisting(span) => {
                    if let Some(param) = fun.formals.iter().position(|decl| *decl == Some(*span)) {
                        summary.writes.push(param);
                    }
                }
                Obligation::AllocIntoMut(span) => {
                    if let Some(param) = fun.formals.iter().position(|decl| *decl == Some(*span)) {
                        summary.alloc_into_mut.push(param);
                    }
                }
                Obligation::Share(span) | Obligation::StoreShare(span) => {
                    if let Some(param) = fun.formals.iter().position(|decl| *decl == Some(*span)) {
                        summary.retained.push(param);
                        if matches!(fact.obligation, Obligation::Share(_)) {
                            summary.independent_retention.push(param);
                        }
                    }
                }
                Obligation::ReadUp(span) => {
                    if fun.outer_slots.get(span).is_none_or(|info| info.live) {
                        up.insert(*span);
                    }
                }
                Obligation::Invoke(span) => {
                    if let Some(formal) = fun.formals.iter().position(|decl| *decl == Some(*span)) {
                        summary.invoked.push(formal);
                    }
                }
                Obligation::EffectVar(var) | Obligation::DirectEffectVar(var) => {
                    used_effect_vars.insert(*var);
                }
                Obligation::OpenEffect => {
                    used_open_effect = true;
                }
                Obligation::DirectOpenEffect => {
                    used_direct_open_effect = true;
                }
                Obligation::Effect(effect) | Obligation::DirectEffect(effect) => {
                    self.record_effect_use(fun, &mut summary, effect, None);
                }
                Obligation::Operation(operation) => {
                    self.record_effect_use(
                        fun,
                        &mut summary,
                        &operation.effect,
                        Some(operation.id),
                    );
                }
                Obligation::Capture => summary.captures = true,
                _ => {}
            }
        }
        summary.writes.sort_unstable();
        summary.writes.dedup();
        summary.alloc_into_mut.sort_unstable();
        summary.alloc_into_mut.dedup();
        summary.retained.sort_unstable();
        summary.retained.dedup();
        summary.independent_retention.sort_unstable();
        summary.invoked.sort_unstable();
        summary.effects.sort();
        summary.effects.dedup();
        summary.effect_uses.sort_unstable();
        summary.effect_uses.dedup();
        summary.normalize_invocations();
        let name = fun.owner;
        let sig = &fun.declared;
        let fn_syntax = self.function_syntax(fun.id);
        let fn_def = self.program.hir.definition(fun.id);
        let is_user_bodied = !fun.is_meta
            && fn_syntax.is_some_and(|s| s.body.is_some())
            && !self.program.hir.is_embedded_stdlib_file(name.file)
            && !self.program.hir.file(name.file).is_interface();
        let is_local_where = !fn_def
            .stmt
            .is_some_and(|stmt| self.is_top_level_stmt(name.file, stmt));
        let is_main = !is_local_where
            && fn_def.name.value == "main"
            && self.program.hir.file(name.file).kind == lang_syntax::parser::FileKind::Executable;
        let sig_safety = if !is_local_where
            && !is_main
            && matches!(
                fn_def.visibility,
                lang_syntax::syntax::Visibility::Public | lang_syntax::syntax::Visibility::Package
            ) {
            lang_source::fix::FixSafety::Contract
        } else {
            lang_source::fix::FixSafety::Safe
        };
        let can_strip =
            is_user_bodied && !fun.has_holes && !fun.has_pruned_meta && fun.via.is_empty();
        for effect in &summary.effects {
            if !sig
                .effects
                .iter()
                .any(|declared| self.program.effect_covers(declared, effect))
            {
                let mut diag = Diagnostic::error(Code::E0612, name, format!("unhandled @{effect}"));
                if let Some(&site) = self.effect_sites.get(&(name, effect.clone()))
                    && site != name
                {
                    diag = diag.with_label(site, format!("@{effect} performed here"));
                }
                diag = diag.with_help(format!(
                    "add `@{effect}` to the function signature or handle it with `with {effect}::...`"
                ));
                if is_user_bodied {
                    diag = diag.with_auto_fix(sig_safety);
                }
                self.error_diag(diag);
            }
            if sig.forbid_all_effects
                || sig.forbid_effects.iter().any(|forbid| {
                    self.program.effect_covers(forbid, effect)
                        || self.program.effect_covers(effect, forbid)
                })
            {
                self.error(
                    Code::E0628,
                    name,
                    format!("function forbids `@{effect}` via `@no(...)` but exercises it"),
                );
            }
        }
        if (used_open_effect || used_direct_open_effect)
            && (sig.forbid_all_effects || !sig.forbid_effects.is_empty())
        {
            if sig.forbid_all_effects {
                self.error(
                    Code::E0628,
                    name,
                    "open-effect callback invocation violates `@no(all)`",
                );
            } else {
                for forbid in &sig.forbid_effects {
                    let missing_forbid = sig.parameters.iter().any(|param| {
                        param.ty.any_nested_callable(&|c| {
                            c.open_effects
                                && !(c.forbid_all_effects
                                    || c.forbid_effects.iter().any(|af| {
                                        self.program.effect_covers(af, forbid)
                                            || self.program.effect_covers(forbid, af)
                                    }))
                        })
                    });
                    if missing_forbid {
                        self.error(
                            Code::E0628,
                            name,
                            format!(
                                "open-effect callback parameter does not satisfy `@no({forbid})` required by enclosing function"
                            ),
                        );
                    }
                }
            }
        }
        if !fun.has_holes
            && let Some(syntax) = self.function_syntax(fun.id)
        {
            for eff_path in &syntax.signature.obligations.effects {
                let Some((concrete, vars)) = self
                    .program
                    .effects
                    .effect_clause_expansions
                    .get(&eff_path.span)
                else {
                    continue;
                };
                if concrete.is_empty() && vars.is_empty() {
                    continue;
                }
                let exercised = concrete.iter().any(|effect| {
                    summary
                        .effects
                        .iter()
                        .any(|actual| self.program.effect_covers(effect, actual))
                }) || vars.iter().any(|var| used_effect_vars.contains(var));
                if !exercised {
                    let label = match (concrete.as_slice(), vars.as_slice()) {
                        ([only], []) => only.clone(),
                        ([], [only]) => self.program.hir.definition(*only).name.value.clone(),
                        _ => eff_path
                            .segments
                            .iter()
                            .map(|seg| seg.name.value.as_str())
                            .collect::<Vec<_>>()
                            .join("::"),
                    };
                    let mut diag = Diagnostic::error(
                        Code::E0626,
                        name,
                        format!("declared @{label} is never exercised"),
                    );
                    if can_strip {
                        diag = diag.with_auto_fix(sig_safety);
                    }
                    self.error_diag(diag);
                }
            }
        } else if !fun.has_holes {
            for effect in &sig.effects {
                if !summary
                    .effects
                    .iter()
                    .any(|actual| self.program.effect_covers(effect, actual))
                {
                    let mut diag = Diagnostic::error(
                        Code::E0626,
                        name,
                        format!("declared @{effect} is never exercised"),
                    );
                    if can_strip {
                        diag = diag.with_auto_fix(sig_safety);
                    }
                    self.error_diag(diag);
                }
            }
            for &var in &sig.effect_vars {
                if !used_effect_vars.contains(&var) {
                    let var_name = &self.program.hir.definition(var).name.value;
                    let mut diag = Diagnostic::error(
                        Code::E0626,
                        name,
                        format!("declared @{var_name} is never exercised"),
                    );
                    if can_strip {
                        diag = diag.with_auto_fix(sig_safety);
                    }
                    self.error_diag(diag);
                }
            }
        }
        for (index, &var) in sig.effect_vars.iter().enumerate() {
            if used_effect_vars.contains(&var)
                && !facts.contains(&Fact {
                    owner: fun.owner,
                    obligation: Obligation::EffectVar(var),
                })
            {
                summary.direct_effect_rows.push(index);
            }
        }
        for &var in &used_effect_vars {
            if !sig.effect_vars.contains(&var) {
                let var_name = &self.program.hir.definition(var).name.value;
                let diag = Diagnostic::error(Code::E0612, name, format!("unhandled @{var_name}"))
                    .with_help(format!("add `@{var_name}` to the function signature"));
                self.error_diag(diag);
            }
        }
        let has_unrestricted_open_param = sig.has_unrestricted_open_effect_param();
        let has_direct_open_param = sig.has_direct_open_effect_param();
        if used_open_effect && !has_unrestricted_open_param {
            if has_direct_open_param {
                self.error(
                    Code::E0616,
                    name,
                    "open '@..' callback may perform ctl and cannot be covered by '@.. @no(ctl)'",
                );
            } else {
                self.error(
                    Code::E0612,
                    name,
                    "unhandled open-effect callback invocation",
                );
            }
        }
        if used_direct_open_effect && !has_unrestricted_open_param && !has_direct_open_param {
            self.error(
                Code::E0612,
                name,
                "unhandled direct open-effect callback invocation",
            );
        }
        let missing_up: Vec<Span> = up.difference(&fun.capture_names).copied().collect();
        let (up_replaced, up_written, up_shared) =
            if !missing_up.is_empty() || !fun.capture_names.is_empty() {
                self.collect_up_usage(fun, facts)
            } else {
                (BTreeSet::new(), BTreeSet::new(), BTreeSet::new())
            };
        if !missing_up.is_empty() {
            let mut entries: Vec<String> = missing_up
                .iter()
                .filter_map(|&span| {
                    let binding_name = self.binding_name_for_span(span)?;
                    let (variable, mode) =
                        Self::infer_up_mode(fun, span, &up_replaced, &up_written, &up_shared);
                    Some(Self::format_up_entry(&binding_name, variable, mode))
                })
                .collect();
            entries.sort();
            entries.dedup();
            let message = if entries.is_empty() {
                "missing &up dependency".to_owned()
            } else {
                format!("missing &up({})", entries.join(", "))
            };
            let mut diag = Diagnostic::error(Code::E0510, name, &message);
            for &decl_span in &missing_up {
                if decl_span != name {
                    diag = diag.with_label(decl_span, "captured outer binding declared here");
                }
            }
            if !entries.is_empty() {
                diag = diag.with_help(format!(
                    "add '&up({})' to the signature",
                    entries.join(", ")
                ));
            }
            if is_user_bodied {
                diag = diag.with_auto_fix(sig_safety);
            }
            self.diagnostics.push(diag);
        }
        let unused_up: Vec<Span> = fun.capture_names.difference(&up).copied().collect();
        if !fun.has_holes && !unused_up.is_empty() {
            let mut entries: Vec<String> = unused_up
                .iter()
                .filter_map(|&span| {
                    let binding_name = self.binding_name_for_span(span)?;
                    let (variable, mode) = fun
                        .capture_decls
                        .get(&span)
                        .copied()
                        .unwrap_or((false, Mode::Plain));
                    Some(Self::format_up_entry(&binding_name, variable, mode))
                })
                .collect();
            entries.sort();
            entries.dedup();
            let message = if entries.is_empty() {
                "unused &up dependency".to_owned()
            } else {
                format!("unused &up({})", entries.join(", "))
            };
            let mut diag = Diagnostic::error(Code::E0529, name, &message);
            if let Some(syntax) = fn_syntax
                && let Some(clause) = syntax
                    .signature
                    .obligations
                    .state
                    .iter()
                    .find(|c| c.kind == StateKind::Environment)
                && clause.span != name
            {
                diag = diag.with_label(clause.span, "declared in '&up(...)' here");
            }
            diag = diag.with_help("remove unused captures from '&up(...)'");
            if can_strip {
                diag = diag.with_auto_fix(sig_safety);
            }
            self.diagnostics.push(diag);
        }
        for &span in up.intersection(&fun.capture_names) {
            if fun.invalid_captures.contains(&span) {
                continue;
            }
            let Some(&(decl_var, decl_mode)) = fun.capture_decls.get(&span) else {
                continue;
            };
            let Some(binding_name) = self.binding_name_for_span(span) else {
                continue;
            };
            if !decl_var && up_replaced.contains(&span) {
                self.error(
                    Code::E0501,
                    name,
                    format!(
                        "captured binding '{binding_name}' cannot be reassigned without 'var' in '&up(...)'"
                    ),
                );
                continue;
            }
            if decl_mode == Mode::Ref && (up_written.contains(&span) || up_shared.contains(&span)) {
                self.error(
                    Code::E0520,
                    name,
                    format!("read-only '&up(ref {binding_name})' capture cannot be mutated"),
                );
                continue;
            }
            if decl_mode == Mode::Mut && up_shared.contains(&span) {
                self.error(
                    Code::E0528,
                    name,
                    format!(
                        "mutable '&up(mut {binding_name})' capture cannot be shared without '^mut'"
                    ),
                );
                continue;
            }
            let (need_var, need_mode) =
                Self::infer_up_mode(fun, span, &up_replaced, &up_written, &up_shared);
            let mode_rank = |m: Mode| match m {
                Mode::Plain => 0,
                Mode::Ref => 1,
                Mode::Mut => 2,
                Mode::Shared => 3,
                _ => 0,
            };
            if !fun.has_holes
                && ((decl_var && !need_var) || mode_rank(decl_mode) > mode_rank(need_mode))
            {
                let declared_text = Self::format_up_entry(&binding_name, decl_var, decl_mode);
                let needed_text = Self::format_up_entry(&binding_name, need_var, need_mode);
                let mut diag = Diagnostic::error(
                    Code::E0529,
                    name,
                    format!("excessive &up({declared_text}); use &up({needed_text})"),
                );
                if let Some(syntax) = fn_syntax
                    && let Some(clause) = syntax
                        .signature
                        .obligations
                        .state
                        .iter()
                        .find(|c| c.kind == StateKind::Environment)
                    && clause.span != name
                {
                    diag = diag.with_label(clause.span, "narrow this '&up(...)' capture mode");
                }
                if can_strip {
                    diag = diag.with_auto_fix(sig_safety);
                }
                self.diagnostics.push(diag);
            }
        }
        if summary.captures && !sig.has_env() {
            let mut diag = Diagnostic::error(
                Code::E0510,
                name,
                "function escapes a live closure environment and requires '&env'",
            );
            diag = diag.with_help("add '&env' to the function signature");
            if is_user_bodied {
                diag = diag.with_auto_fix(sig_safety);
            }
            self.diagnostics.push(diag);
        } else if !fun.has_holes && !summary.captures && sig.has_env() {
            let mut diag = Diagnostic::error(
                Code::E0529,
                name,
                "unused '&env' clause on function that does not escape a live closure environment",
            );
            if let Some(syntax) = fn_syntax
                && let Some(clause) = syntax
                    .signature
                    .obligations
                    .state
                    .iter()
                    .find(|c| c.kind == StateKind::Env)
                && clause.span != name
            {
                diag = diag.with_label(clause.span, "remove unused '&env' here");
            }
            if can_strip {
                diag = diag.with_auto_fix(sig_safety);
            }
            self.diagnostics.push(diag);
        }
        if let Some(syntax) = fn_syntax
            && syntax.body.is_some()
            && !fun.is_meta
        {
            let has_sig_shared = sig.parameters.iter().any(|p| p.mode == Mode::Shared)
                || syntax
                    .signature
                    .obligations
                    .state
                    .iter()
                    .filter(|c| c.kind == StateKind::Environment)
                    .flat_map(|c| &c.bindings)
                    .any(|(st, _)| st.mode == Mode::Shared);
            let has_sig_mut = sig.parameters.iter().any(|p| p.mode == Mode::Mut)
                || syntax
                    .signature
                    .obligations
                    .state
                    .iter()
                    .filter(|c| c.kind == StateKind::Environment)
                    .flat_map(|c| &c.bindings)
                    .any(|(st, _)| st.mode == Mode::Mut || st.variable);
            let has_live_bare_up = syntax
                .signature
                .obligations
                .state
                .iter()
                .filter(|c| c.kind == StateKind::Environment)
                .flat_map(|c| &c.bindings)
                .any(|(st, ident)| {
                    st.mode == Mode::Plain
                        && !st.variable
                        && self
                            .declaration(ident.span)
                            .and_then(|decl| fun.outer_slots.get(&decl))
                            .is_some_and(|slot| slot.live)
                });
            let has_sig_ref = sig.parameters.iter().any(|p| p.mode == Mode::Ref)
                || syntax
                    .signature
                    .obligations
                    .state
                    .iter()
                    .filter(|c| c.kind == StateKind::Environment)
                    .flat_map(|c| &c.bindings)
                    .any(|(st, _)| st.mode == Mode::Ref)
                || has_live_bare_up;
            let has_root_via = sig.parameters.iter().any(|p| p.mode == Mode::Via);
            if !has_sig_shared && !has_sig_mut {
                let via_unconditional_write = has_root_via
                    && sig.parameters.iter().enumerate().any(|(i, p)| {
                        p.mode == Mode::Via
                            && (summary.writes.contains(&i) || summary.retained.contains(&i))
                    });
                if via_unconditional_write && matches!(syntax.write_mode, Mode::Plain | Mode::Ref) {
                    let mut diag = Diagnostic::error(
                        Code::E0510,
                        name,
                        "function unconditionally mutates a 'via' parameter and requires 'mut fn'",
                    );
                    diag = diag.with_help("prefix this function declaration with 'mut fn'");
                    if is_user_bodied {
                        diag = diag.with_auto_fix(sig_safety);
                    }
                    self.diagnostics.push(diag);
                } else if !fun.has_holes
                    && !via_unconditional_write
                    && syntax.write_mode == Mode::Mut
                    && has_root_via
                {
                    let expected = if has_sig_ref { "'ref fn'" } else { "'fn'" };
                    let mut diag = Diagnostic::error(
                        Code::E0529,
                        name,
                        format!(
                            "unused 'mut fn' prefix on function that does not unconditionally mutate a 'via' parameter; use {expected}"
                        ),
                    );
                    diag = diag.with_help(if has_sig_ref {
                        "replace 'mut fn' with 'ref fn'"
                    } else {
                        "remove 'mut' from the function declaration"
                    });
                    if can_strip {
                        diag = diag.with_auto_fix(sig_safety);
                    }
                    self.diagnostics.push(diag);
                } else if !via_unconditional_write
                    && has_live_bare_up
                    && syntax.write_mode == Mode::Plain
                {
                    let mut diag = Diagnostic::error(
                        Code::E0510,
                        name,
                        "function reads live outer binding via '&up(...)' and requires 'ref fn'",
                    );
                    diag = diag.with_help("prefix this function declaration with 'ref fn'");
                    if is_user_bodied {
                        diag = diag.with_auto_fix(sig_safety);
                    }
                    self.diagnostics.push(diag);
                } else if !fun.has_holes
                    && !via_unconditional_write
                    && !has_sig_ref
                    && syntax.write_mode == Mode::Ref
                {
                    let mut diag = Diagnostic::error(
                        Code::E0529,
                        name,
                        "excessive 'ref fn' prefix on function without 'ref' parameter or live '&up(...)' read capture",
                    );
                    diag = diag.with_help("remove 'ref' from the function declaration");
                    if can_strip {
                        diag = diag.with_auto_fix(sig_safety);
                    }
                    self.diagnostics.push(diag);
                }
            }
        }
        if let Some(syntax) = self.function_syntax(fun.id)
            && let Some(body) = syntax.body
            && !syntax.generics.is_empty()
        {
            let (drop_set, dup_set, suspend_set) =
                self.compute_generic_linearity(syntax, body, &summary);
            summary.forbids_linear_drop = drop_set;
            summary.forbids_linear_dup = dup_set;
            summary.forbids_linear_suspend = suspend_set;
        }
        summary
    }

    pub(super) fn binding_name_for_span(&self, span: Span) -> Option<String> {
        let name = self
            .definition(span)
            .map(|id| self.program.hir.definition(id).name.value.clone())?;
        (!name.is_empty()).then_some(name)
    }

    pub(super) fn collect_up_usage(
        &self,
        fun: &DefinitionCheck,
        facts: &BTreeSet<Fact>,
    ) -> (BTreeSet<Span>, BTreeSet<Span>, BTreeSet<Span>) {
        let mut up_replaced = BTreeSet::new();
        let mut up_written = BTreeSet::new();
        let mut up_shared = BTreeSet::new();
        for fact in facts.iter().filter(|f| f.owner == fun.owner) {
            match &fact.obligation {
                Obligation::Replace(span) => {
                    up_replaced.insert(*span);
                }
                Obligation::Write(span) | Obligation::WriteExisting(span) => {
                    up_written.insert(*span);
                }
                Obligation::Share(span)
                | Obligation::StoreShare(span)
                | Obligation::NeedsSharing(span) => {
                    up_shared.insert(*span);
                }
                _ => {}
            }
        }
        for (&decl, info) in &fun.outer_slots {
            if let Some(draft_span) = info.draft_source {
                if up_written.contains(&draft_span) {
                    up_written.insert(decl);
                }
                if up_shared.contains(&draft_span) {
                    up_shared.insert(decl);
                }
            }
        }
        (up_replaced, up_written, up_shared)
    }

    pub(super) fn infer_up_mode(
        fun: &DefinitionCheck,
        span: Span,
        up_replaced: &BTreeSet<Span>,
        up_written: &BTreeSet<Span>,
        up_shared: &BTreeSet<Span>,
    ) -> (bool, Mode) {
        let outer_info = fun
            .outer_slots
            .get(&span)
            .copied()
            .unwrap_or(OuterSlotInfo {
                mode: Mode::Plain,
                live: true,
                draft_source: None,
            });
        let variable = up_replaced.contains(&span);
        let mode = if up_shared.contains(&span) {
            Mode::Shared
        } else if up_written.contains(&span) {
            if outer_info.mode == Mode::Shared {
                Mode::Shared
            } else {
                Mode::Mut
            }
        } else if variable {
            outer_info.mode
        } else if outer_info.mode != Mode::Plain {
            Mode::Ref
        } else {
            Mode::Plain
        };
        (variable, mode)
    }

    fn format_up_entry(name: &str, variable: bool, mode: Mode) -> String {
        let var_prefix = if variable { "var " } else { "" };
        let mode_prefix = match mode {
            Mode::Mut => "mut ",
            Mode::Shared => "^mut ",
            Mode::Ref => "ref ",
            _ => "",
        };
        format!("{var_prefix}{mode_prefix}{name}")
    }

    pub(in crate::check) fn storage_contracts(&self, fun: &DefinitionCheck) -> Vec<StorageUpdate> {
        self.describe_storage_updates(&fun.formals, &fun.updates)
    }

    pub(in crate::check) fn describe_storage_updates(
        &self,
        formals: &[Option<Span>],
        entries: &BTreeMap<Region, Replacement>,
    ) -> Vec<StorageUpdate> {
        let formal_index = |source| formals.iter().position(|formal| *formal == Some(source));
        let mut updates: Vec<_> = entries
            .iter()
            .filter_map(|(region, update)| {
                let formal = formal_index(region.source)?;
                let mut sources = BTreeSet::new();
                update
                    .value
                    .visit_origins(&mut Vec::new(), &mut |result_path, origin| {
                        if let Some(formal) = formal_index(origin.region.source) {
                            sources.insert(ReturnSource {
                                formal,
                                source_path: origin.region.selection.clone(),
                                result_path: result_path.to_vec(),
                                access: origin.mode,
                            });
                        }
                    });
                Some(StorageUpdate {
                    formal,
                    path: region.selection.clone(),
                    sources: sources.into_iter().collect(),
                    callback_returns: self.callback_return_contracts(formals, &update.value),
                    snapshot_projections: Vec::new(),
                    allocations: Datum::return_allocations(std::slice::from_ref(&update.value)),
                    definite: update.definite,
                    constructs: update.value.requires_new,
                })
            })
            .collect();
        updates.sort_unstable();
        updates
    }
}
