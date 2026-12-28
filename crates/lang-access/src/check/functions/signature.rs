use super::super::*;
use super::FixClosure;

impl Analyzer<'_> {
    pub(in crate::check) fn solve_fix_effect_closure(
        &self,
        base_facts: &BTreeSet<Fact>,
    ) -> (Vec<Rule<Fact>>, BTreeSet<Fact>, BTreeMap<Fact, usize>) {
        let mut fix_rules = self.rules.clone();
        let mut distinct_effects = BTreeSet::new();
        let mut distinct_ops = BTreeSet::new();
        for fact in base_facts {
            match &fact.obligation {
                Obligation::Effect(effect) => {
                    distinct_effects.insert(effect.clone());
                }
                Obligation::Operation(op) => {
                    distinct_ops.insert(op.clone());
                }
                _ => {}
            }
        }
        for edge in &self.call_edges {
            for effect in &distinct_effects {
                let ops = self.effect_operations(effect);
                let handled = !ops.is_empty() && ops.iter().all(|op| edge.handled_ops.contains(op));
                if !handled {
                    fix_rules.push(Rule {
                        premises: vec![Fact {
                            owner: edge.callee_owner,
                            obligation: Obligation::Effect(effect.clone()),
                        }],
                        conclusion: Fact {
                            owner: edge.caller_owner,
                            obligation: Obligation::Effect(effect.clone()),
                        },
                    });
                }
            }
            for op in &distinct_ops {
                if !edge.handled_ops.contains(op) {
                    fix_rules.push(Rule {
                        premises: vec![Fact {
                            owner: edge.callee_owner,
                            obligation: Obligation::Operation(op.clone()),
                        }],
                        conclusion: Fact {
                            owner: edge.caller_owner,
                            obligation: Obligation::Operation(op.clone()),
                        },
                    });
                }
            }
        }
        let (fix_facts, derived_by) = horn::solve_with_witnesses(&fix_rules);
        (fix_rules, fix_facts, derived_by)
    }

    pub(in crate::check) fn build_inferred_signature(
        &self,
        fun: &DefinitionCheck,
        summary: &Summary,
        base_facts: &BTreeSet<Fact>,
        fix: FixClosure<'_>,
        owner_names: &BTreeMap<Span, String>,
    ) -> crate::InferredSignature {
        let FixClosure {
            rules: fix_rules,
            facts: fix_facts,
            derived_by,
        } = fix;
        let def = self.program.hir.definition(fun.id);
        let is_local_where = !def
            .stmt
            .is_some_and(|stmt| self.is_top_level_stmt(fun.owner.file, stmt));
        let is_main = !is_local_where
            && def.name.value == "main"
            && self.program.hir.file(fun.owner.file).kind
                == lang_syntax::parser::FileKind::Executable;

        let mut effect_fact_map: BTreeMap<String, Vec<Fact>> = BTreeMap::new();
        for fact in fix_facts.iter().filter(|f| f.owner == fun.owner) {
            match &fact.obligation {
                Obligation::Effect(effect) => {
                    effect_fact_map
                        .entry(effect.clone())
                        .or_default()
                        .push(fact.clone());
                }
                Obligation::Operation(op) => {
                    effect_fact_map
                        .entry(op.effect.clone())
                        .or_default()
                        .push(fact.clone());
                }
                _ => {}
            }
        }
        let all_effects: Vec<String> = effect_fact_map.keys().cloned().collect();
        let mut effects = Vec::new();
        for eff in &all_effects {
            let covered_by_other = all_effects
                .iter()
                .any(|other| other != eff && self.program.effect_covers(other, eff));
            if !covered_by_other {
                effects.push(eff.clone());
            }
        }

        let mut effect_causes = BTreeMap::new();
        for eff in &effects {
            if let Some(candidate_facts) = effect_fact_map.get(eff) {
                let mut best_chain: Option<Vec<String>> = None;
                for fact in candidate_facts {
                    let chain =
                        Self::extract_causal_chain(fact, fix_rules, derived_by, owner_names);
                    if best_chain
                        .as_ref()
                        .is_none_or(|cur| chain.len() < cur.len())
                    {
                        best_chain = Some(chain);
                    }
                }
                if let Some(chain) = best_chain {
                    effect_causes.insert(eff.clone(), chain);
                }
            }
        }

        let exercised = |slots: &[usize]| {
            slots.iter().any(|&i| {
                fun.formals
                    .get(i)
                    .and_then(|decl| *decl)
                    .is_some_and(|span| !fun.via.contains(&span))
            })
        };
        let needs_mut = exercised(&summary.writes);
        let needs_shared_mut = exercised(&summary.retained);
        let needs_capture = summary.captures;

        let (up_replaced, up_written, up_shared) = self.collect_up_usage(fun, base_facts);
        let mut up_spans = BTreeSet::new();
        for fact in base_facts.iter().filter(|f| f.owner == fun.owner) {
            if let Obligation::ReadUp(span) = &fact.obligation {
                up_spans.insert(*span);
            }
        }

        let mut up_captures = Vec::new();
        for span in up_spans {
            if fun.outer_slots.get(&span).is_some_and(|info| !info.live) {
                continue;
            }
            let Some(name) = self.binding_name_for_span(span) else {
                continue;
            };
            let (variable, mode) =
                Self::infer_up_mode(fun, span, &up_replaced, &up_written, &up_shared);
            up_captures.push(crate::InferredUpCapture {
                binding_span: span,
                name,
                variable,
                mode,
            });
        }
        up_captures.sort_by(|a, b| a.name.cmp(&b.name));

        let return_mode = if fun.returned_new
            && self.program.is_writable(&fun.declared.result) != Some(false)
            && !self.program.is_must_consume(&fun.declared.result)
        {
            Some(crate::InferredReturnMode::New)
        } else {
            None
        };

        let mut return_contained_set = BTreeSet::new();
        for entry in &fun.return_sources {
            if entry.result_path.is_empty() {
                continue;
            }
            if entry.access == Access::Immutable {
                continue;
            }
            if let Some(Some(formal_span)) = fun.formals.get(entry.formal)
                && let Some(param_id) = self.definition(*formal_span)
            {
                let param_name = self.program.hir.definition(param_id).name.value.clone();
                return_contained_set.insert((entry.access, param_name));
            }
        }
        let return_contained: Vec<_> = return_contained_set.into_iter().collect();

        let has_shared = fun
            .declared
            .parameters
            .iter()
            .any(|p| p.mode == Mode::Shared)
            || up_captures.iter().any(|u| u.mode == Mode::Shared);
        let has_mut = fun.declared.parameters.iter().any(|p| p.mode == Mode::Mut)
            || up_captures
                .iter()
                .any(|u| u.mode == Mode::Mut || u.variable)
            || fun.declared.parameters.iter().enumerate().any(|(i, p)| {
                p.mode == Mode::Via
                    && (summary.writes.contains(&i) || summary.retained.contains(&i))
            });
        let has_ref = fun.declared.parameters.iter().any(|p| p.mode == Mode::Ref)
            || up_captures
                .iter()
                .any(|u| u.mode == Mode::Ref || (u.mode == Mode::Plain && !u.variable));
        let required_write_mode = if has_shared {
            Mode::Shared
        } else if has_mut {
            Mode::Mut
        } else if has_ref {
            Mode::Ref
        } else {
            Mode::Plain
        };

        crate::InferredSignature {
            def_id: fun.id,
            owner_span: fun.owner,
            visibility: def.visibility,
            is_local_where,
            is_main,
            is_meta: fun.is_meta,
            has_holes: fun.has_holes,
            has_pruned_meta: fun.has_pruned_meta,
            has_via: !fun.via.is_empty() || !fun.member_axes.is_empty(),
            effects,
            effect_causes,
            needs_mut,
            needs_shared_mut,
            needs_capture,
            required_write_mode,
            up_captures,
            return_mode,
            return_contained,
        }
    }

    pub(super) fn extract_causal_chain(
        root: &Fact,
        rules: &[Rule<Fact>],
        derived_by: &BTreeMap<Fact, usize>,
        owner_names: &BTreeMap<Span, String>,
    ) -> Vec<String> {
        let mut chain = Vec::new();
        let mut visited = BTreeSet::new();
        let mut current = root.clone();
        loop {
            if let Some(name) = owner_names.get(&current.owner)
                && chain.last() != Some(name)
            {
                chain.push(name.clone());
            }
            if !visited.insert(current.clone()) {
                break;
            }
            let Some(&rule_idx) = derived_by.get(&current) else {
                break;
            };
            let Some(rule) = rules.get(rule_idx) else {
                break;
            };
            let next = rule
                .premises
                .iter()
                .find(|p| p.owner != current.owner)
                .or_else(|| rule.premises.first());
            match next {
                Some(premise) => current = premise.clone(),
                None => break,
            }
        }
        chain
    }

    pub(super) fn is_top_level_stmt(&self, file: FileId, target: StmtId) -> bool {
        fn contains_stmt(ast: &Ast, items: &[StmtId], target: StmtId) -> bool {
            for &item in items {
                if item == target {
                    return true;
                }
                if let StmtKind::Sub {
                    items: sub_items, ..
                } = &ast.stmt(item).value.kind
                    && contains_stmt(ast, sub_items, target)
                {
                    return true;
                }
            }
            false
        }
        let ast = self.ast(file);
        contains_stmt(ast, &ast.items, target)
    }

    pub(super) fn scan_body_flags(&self, file: FileId, body: ExprId) -> (bool, bool) {
        use lang_syntax::visit::{AstVisitor, walk_expr};

        struct BodyFlagsScanner {
            holes: bool,
            meta: bool,
        }

        impl<'ast> AstVisitor<'ast> for BodyFlagsScanner {
            fn visit_ty(&mut self, _ast: &'ast Ast, _id: lang_syntax::syntax::TypeId) {}

            fn visit_expr(&mut self, ast: &'ast Ast, id: ExprId) {
                match &ast.expr(id).value {
                    Expr::Hole => self.holes = true,
                    Expr::If { is_meta: true, .. }
                    | Expr::Match { is_meta: true, .. }
                    | Expr::GuardMatch { is_meta: true, .. } => {
                        self.meta = true;
                        walk_expr(self, ast, id);
                    }
                    _ => walk_expr(self, ast, id),
                }
            }
        }

        let mut scanner = BodyFlagsScanner {
            holes: false,
            meta: false,
        };
        scanner.visit_expr(self.ast(file), body);
        (scanner.holes, scanner.meta)
    }
}
