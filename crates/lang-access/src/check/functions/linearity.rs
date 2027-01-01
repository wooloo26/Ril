use super::super::*;

impl Analyzer<'_> {
    pub(super) fn compute_generic_linearity(
        &self,
        fun: &Function,
        body: ExprId,
        summary: &Summary,
    ) -> (Vec<usize>, Vec<usize>, Vec<usize>) {
        let generic_index: BTreeMap<DefinitionId, usize> = fun
            .generics
            .iter()
            .enumerate()
            .filter_map(|(idx, g)| self.definition(g.name.span).map(|id| (id, idx)))
            .collect();
        if generic_index.is_empty() {
            return (Vec::new(), Vec::new(), Vec::new());
        }

        let mut walker = GenericLinearityWalker {
            analyzer: self,
            ast: self.ast(fun.name.span.file),
            generic_index: &generic_index,
            forbids_drop: BTreeSet::new(),
            forbids_dup: BTreeSet::new(),
            tracked: BTreeMap::new(),
            guarded_counts: BTreeMap::new(),
            pending_inputs: Vec::new(),
            loop_outer_stack: Vec::new(),
            loop_local_stack: Vec::new(),
            loop_break_lives: Vec::new(),
        };

        let mut live: BTreeSet<DefinitionId> = BTreeSet::new();
        let mut param_modes: Vec<(Mode, BTreeSet<usize>)> = Vec::new();
        for p in &fun.signature.params {
            if p.is_meta {
                continue;
            }
            if let Some(name) = &p.name
                && let Some(def_id) = self.definition(name.span)
                && let Some(ty) = self.program.bindings.get(&def_id)
            {
                let indices = walker.collect_generic_indices(ty);
                if !indices.is_empty() {
                    if name.value == "_" {
                        if matches!(p.mode, Mode::Plain | Mode::New | Mode::Via) {
                            walker.forbids_drop.extend(indices.iter().copied());
                        }
                    } else {
                        if matches!(p.mode, Mode::Plain | Mode::New | Mode::Via) {
                            walker.tracked.insert(def_id, indices.clone());
                            live.insert(def_id);
                        }
                        param_modes.push((p.mode, indices));
                    }
                }
            }
        }

        let diverged = walker.walk_expr(body, &mut live);
        if !diverged {
            walker.mark_unguarded_live_drops(&live);
        }

        let mut forbids_suspend = BTreeSet::new();
        let has_ctl = summary
            .effects
            .iter()
            .any(|eff| self.program.effect_has_ctl(eff));
        if has_ctl {
            for (mode, indices) in &param_modes {
                if matches!(mode, Mode::Plain | Mode::New) {
                    forbids_suspend.extend(indices.iter().copied());
                }
            }
        }
        (
            walker.forbids_drop.into_iter().collect(),
            walker.forbids_dup.into_iter().collect(),
            forbids_suspend.into_iter().collect(),
        )
    }
}

struct GenericLinearityWalker<'a> {
    analyzer: &'a Analyzer<'a>,
    ast: &'a Ast,
    generic_index: &'a BTreeMap<DefinitionId, usize>,
    forbids_drop: BTreeSet<usize>,
    forbids_dup: BTreeSet<usize>,
    tracked: BTreeMap<DefinitionId, BTreeSet<usize>>,
    guarded_counts: BTreeMap<DefinitionId, usize>,
    // Evaluated inputs remain live until every argument or aggregate
    // initializer succeeds. Nested lists own disjoint suffixes.
    pending_inputs: Vec<usize>,
    loop_outer_stack: Vec<BTreeSet<DefinitionId>>,
    loop_local_stack: Vec<(Vec<DefinitionId>, usize)>,
    loop_break_lives: Vec<Vec<BTreeSet<DefinitionId>>>,
}

impl GenericLinearityWalker<'_> {
    fn collect_generic_indices(&self, ty: &Ty) -> BTreeSet<usize> {
        let mut params = BTreeSet::new();
        self.analyzer.program.collect_type_params(ty, &mut params);
        params
            .into_iter()
            .filter(|pid| {
                self.generic_index.contains_key(pid)
                    && self
                        .analyzer
                        .program
                        .type_param_in_must_consume_position(ty, *pid)
            })
            .filter_map(|pid| self.generic_index.get(&pid).copied())
            .collect()
    }

    fn mark_drop(&mut self, ty: &Ty) {
        self.forbids_drop.extend(self.collect_generic_indices(ty));
    }

    fn mark_dup(&mut self, ty: &Ty) {
        self.forbids_dup.extend(self.collect_generic_indices(ty));
    }

    fn mark_drop_def(&mut self, def_id: DefinitionId) {
        if let Some(indices) = self.tracked.get(&def_id) {
            self.forbids_drop.extend(indices.iter().copied());
        }
    }

    fn mark_dup_def(&mut self, def_id: DefinitionId) {
        if let Some(indices) = self.tracked.get(&def_id) {
            self.forbids_dup.extend(indices.iter().copied());
        }
    }

    fn is_guarded(&self, def_id: DefinitionId) -> bool {
        self.guarded_counts.get(&def_id).copied().unwrap_or(0) > 0
    }

    fn mark_unguarded_live_drops(&mut self, live: &BTreeSet<DefinitionId>) {
        self.forbids_drop
            .extend(self.pending_inputs.iter().copied());
        let unguarded: Vec<DefinitionId> = live
            .iter()
            .copied()
            .filter(|&id| !self.is_guarded(id))
            .collect();
        for def_id in unguarded {
            self.mark_drop_def(def_id);
        }
    }

    fn mark_interrupted_loop_inputs(&mut self) {
        // Transfers only abandon initializers started inside this loop.
        // An enclosing aggregate can finish after the loop exits.
        if let Some((_, start)) = self.loop_local_stack.last() {
            self.forbids_drop
                .extend(self.pending_inputs.iter().skip(*start).copied());
        }
    }

    fn known_success(&self, mut input: ExprId) -> bool {
        // A constructor may itself evaluate fallible expressions. Walk it
        // first, then omit only the outer, unreachable error branch.
        while let Expr::Cast { value, .. } = self.ast.expr(input).value {
            input = value;
        }
        let node = self.ast.expr(input);
        let Expr::Call { callee, .. } = node.value else {
            return false;
        };
        let Some(id) = self.analyzer.definition(self.ast.expr(callee).span) else {
            return false;
        };
        let hir = &self.analyzer.program.hir;
        let definition = hir.definition(id);
        let ty = self.analyzer.ty(node.span);
        matches!(definition.kind, DefinitionKind::Variant(_))
            && ((definition.name.value == "Some" && ty.is_option(hir))
                || (definition.name.value == "Ok" && ty.is_result(hir)))
    }

    fn reserve_input(&mut self, value: ExprId) {
        let node = self.ast.expr(value);
        if let Expr::Path(path) = &node.value
            && let Some(definition) = self.analyzer.definition(path.span)
            && self.is_guarded(definition)
        {
            return;
        }
        let indices = self.collect_generic_indices(self.analyzer.ty(node.span));
        self.pending_inputs.extend(indices);
    }

    fn walk_members(
        &mut self,
        items: impl Iterator<Item = ExprId>,
        live: &mut BTreeSet<DefinitionId>,
    ) -> bool {
        let prior = self.pending_inputs.len();
        let mut items = items.peekable();
        let mut diverged = false;
        while let Some(item) = items.next() {
            if self.walk_expr(item, live) {
                diverged = true;
                break;
            }
            if items.peek().is_some() {
                self.reserve_input(item);
            }
        }
        self.pending_inputs.truncate(prior);
        diverged
    }

    fn walk_call_inputs(
        &mut self,
        args: &[lang_syntax::syntax::Argument],
        live: &mut BTreeSet<DefinitionId>,
    ) -> bool {
        let prior = self.pending_inputs.len();
        let diverged = args.iter().enumerate().any(|(index, arg)| {
            if matches!(arg.mode, Mode::Ref | Mode::Mut | Mode::Shared) {
                return self.walk_borrowed_place(arg.value, live);
            }
            if self.walk_expr(arg.value, live) {
                return true;
            }
            if index + 1 < args.len() {
                self.reserve_input(arg.value);
            }
            false
        });
        self.pending_inputs.truncate(prior);
        diverged
    }

    fn consume_def(&mut self, def_id: DefinitionId, live: &mut BTreeSet<DefinitionId>) {
        if self.tracked.contains_key(&def_id) && !live.remove(&def_id) {
            self.mark_dup_def(def_id);
        }
    }

    fn record_binding(
        &mut self,
        id: DefinitionId,
        storage: &Storage,
        owning: bool,
        live: &mut BTreeSet<DefinitionId>,
        introduced: &mut Vec<DefinitionId>,
    ) {
        let Some(ty) = self.analyzer.program.bindings.get(&id) else {
            return;
        };
        let indices = self.collect_generic_indices(ty);
        if indices.is_empty() {
            return;
        }
        if storage.variable {
            self.forbids_dup.extend(indices.iter().copied());
        }
        if owning && matches!(storage.mode, Mode::Plain | Mode::New | Mode::Via) {
            self.tracked.insert(id, indices);
            if live.insert(id) {
                introduced.push(id);
            }
        }
    }

    fn finish_scope(
        &mut self,
        live: &mut BTreeSet<DefinitionId>,
        introduced: &[DefinitionId],
        block_guarded: &BTreeSet<DefinitionId>,
    ) {
        for &def_id in introduced {
            if live.remove(&def_id) && !block_guarded.contains(&def_id) && !self.is_guarded(def_id)
            {
                self.mark_drop_def(def_id);
            }
        }
        for &def_id in block_guarded {
            live.remove(&def_id);
            if let Some(cnt) = self.guarded_counts.get_mut(&def_id) {
                *cnt = cnt.saturating_sub(1);
                if *cnt == 0 {
                    self.guarded_counts.remove(&def_id);
                }
            }
        }
    }

    fn release_guards(&mut self, block_guarded: &BTreeSet<DefinitionId>) {
        for &def_id in block_guarded {
            if let Some(cnt) = self.guarded_counts.get_mut(&def_id) {
                *cnt = cnt.saturating_sub(1);
                if *cnt == 0 {
                    self.guarded_counts.remove(&def_id);
                }
            }
        }
    }

    fn merge_branches(
        &mut self,
        base_live: &BTreeSet<DefinitionId>,
        surviving: &[BTreeSet<DefinitionId>],
        live: &mut BTreeSet<DefinitionId>,
    ) -> bool {
        if surviving.is_empty() {
            live.clear();
            return true;
        }
        let mut next_live = BTreeSet::new();
        for &def_id in base_live {
            let live_count = surviving.iter().filter(|b| b.contains(&def_id)).count();
            if live_count == surviving.len() {
                next_live.insert(def_id);
            } else if live_count > 0 {
                // Consumed on some surviving branches and left unconsumed on others.
                self.mark_drop_def(def_id);
            }
        }
        *live = next_live;
        false
    }

    fn mark_refutable_pattern_mismatch_drops(&mut self, pat: PatternId, val_ty: &Ty) {
        let pnode = self.ast.pattern(pat);
        match &pnode.value {
            Pattern::Constructor(path, _) => {
                let matched_variant = self
                    .analyzer
                    .definition(path.span)
                    .map(|id| self.analyzer.program.hir.definition(id).name.value.clone())
                    .or_else(|| path.segments.last().map(|s| s.name.value.clone()));
                if let Ty::Adt(adt) = val_ty.base_ty()
                    && let Some(variants) = self.analyzer.program.sum_variants_ref(adt)
                    && let Some(vname) = matched_variant
                {
                    for (name, payloads) in variants.iter() {
                        if name != &vname {
                            for pty in payloads {
                                self.mark_drop(pty);
                            }
                        }
                    }
                    return;
                }
                self.mark_drop(val_ty);
            }
            Pattern::Binding(_, _) | Pattern::Wildcard | Pattern::Unit => {}
            _ => {
                self.mark_drop(val_ty);
            }
        }
    }

    fn walk_pattern(
        &mut self,
        pat: PatternId,
        owning: bool,
        live: &mut BTreeSet<DefinitionId>,
        introduced: &mut Vec<DefinitionId>,
    ) {
        let node = self.ast.pattern(pat);
        match &node.value {
            Pattern::Wildcard => {
                if owning {
                    self.mark_drop(self.analyzer.ty(node.span));
                }
            }
            Pattern::Rest(None) => {
                if owning
                    && let Some(skipped) =
                        self.analyzer.program.rest_pattern_skipped.get(&node.span)
                {
                    for ty in skipped {
                        self.mark_drop(ty);
                    }
                }
            }
            Pattern::Binding(storage, name) => {
                if let Some(id) = self.analyzer.definition(name.span) {
                    self.record_binding(id, storage, owning, live, introduced);
                }
            }
            Pattern::DynamicConstructor {
                payload: Some(p), ..
            } => {
                self.walk_pattern(*p, owning, live, introduced);
            }
            Pattern::Tuple(items)
            | Pattern::Wrap(_, items)
            | Pattern::Or(items)
            | Pattern::Constructor(_, Some(items))
            | Pattern::Slice {
                elements: items, ..
            } => {
                for &item in items {
                    self.walk_pattern(item, owning, live, introduced);
                }
            }
            Pattern::Record { fields, rest } => {
                for field in fields {
                    if let Some(p) = field.pattern {
                        self.walk_pattern(p, owning, live, introduced);
                    } else if let Some(id) = self.analyzer.definition(field.name.span) {
                        self.record_binding(id, &field.storage, owning, live, introduced);
                    }
                }
                if let Some(rest_name) = rest.binding()
                    && let Some(id) = self.analyzer.definition(rest_name.span)
                {
                    self.record_binding(id, &Storage::default(), owning, live, introduced);
                }
            }
            Pattern::Subset { binding, .. }
            | Pattern::Typed {
                pattern: binding, ..
            } => self.walk_pattern(*binding, owning, live, introduced),
            _ => {}
        }
    }

    fn walk_borrowed_place(&mut self, expr: ExprId, live: &mut BTreeSet<DefinitionId>) -> bool {
        let node = self.ast.expr(expr);
        match &node.value {
            Expr::Path(_) => false,
            Expr::Member { base, member, .. } => {
                let d = self.walk_borrowed_place(*base, live);
                if d {
                    return true;
                }
                if let lang_syntax::syntax::Member::Computed(idx) = member {
                    return self.walk_expr(*idx, live);
                }
                false
            }
            Expr::Raw { base, .. } => self.walk_borrowed_place(*base, live),
            Expr::Index { base, index, .. } => {
                if self.walk_borrowed_place(*base, live) {
                    return true;
                }
                self.walk_expr(*index, live)
            }
            Expr::Unary { op, value } if matches!(op.value.as_str(), "ref" | "mut" | "^mut") => {
                self.walk_borrowed_place(*value, live)
            }
            _ => {
                let d = self.walk_expr(expr, live);
                if !d {
                    self.mark_drop(self.analyzer.ty(node.span));
                }
                d
            }
        }
    }

    fn walk_condition(
        &mut self,
        condition: &lang_syntax::syntax::Condition,
        live: &mut BTreeSet<DefinitionId>,
        introduced: &mut Vec<DefinitionId>,
    ) -> bool {
        for item in &condition.items {
            match item {
                lang_syntax::syntax::ConditionItem::Expr(e) => {
                    if self.walk_expr(*e, live) {
                        return true;
                    }
                }
                lang_syntax::syntax::ConditionItem::Let {
                    mode,
                    pattern,
                    value,
                    ..
                } => {
                    let owning = matches!(mode, Mode::Plain | Mode::New | Mode::Via);
                    if owning {
                        if self.walk_expr(*value, live) {
                            return true;
                        }
                        let val_ty = self.analyzer.ty(self.ast.expr(*value).span);
                        self.mark_refutable_pattern_mismatch_drops(*pattern, val_ty);
                    } else if self.walk_borrowed_place(*value, live) {
                        return true;
                    }
                    self.walk_pattern(*pattern, owning, live, introduced);
                }
            }
        }
        false
    }

    fn mark_container_iter_dup(&mut self, src_ty: &Ty) {
        match src_ty {
            Ty::Array(item) => self.mark_dup(&item.ty),
            Ty::Map(k, v) => {
                self.mark_dup(k);
                self.mark_dup(&v.ty);
            }
            _ => {
                if let Some(elem) = src_ty.as_set(&self.analyzer.program.hir) {
                    self.mark_dup(elem);
                }
            }
        }
    }

    fn is_defined_inside(&self, def_id: DefinitionId, span: Span) -> bool {
        let dspan = self.analyzer.program.hir.definition(def_id).name.span;
        dspan.file == span.file && dspan.start >= span.start && dspan.end <= span.end
    }

    fn walk_expr(&mut self, id: ExprId, live: &mut BTreeSet<DefinitionId>) -> bool {
        let node = self.ast.expr(id);
        match &node.value {
            Expr::Path(path) => {
                if let Some(def_id) = self.analyzer.definition(path.span) {
                    self.consume_def(def_id, live);
                }
                false
            }
            Expr::Unary { op, value } => {
                if matches!(op.value.as_str(), "ref" | "mut" | "^mut") {
                    self.walk_borrowed_place(*value, live)
                } else {
                    let d = self.walk_expr(*value, live);
                    if !d && op.value == "^" && !self.known_success(*value) {
                        self.mark_unguarded_live_drops(live);
                    }
                    d
                }
            }
            Expr::Cast { value, .. } | Expr::Meta(value) => self.walk_expr(*value, live),
            Expr::Binary { op, left, right } => {
                if op.value == "=" {
                    self.mark_drop(self.analyzer.ty(self.ast.expr(*left).span));
                    match &self.ast.expr(*left).value {
                        Expr::Path(_) => {}
                        Expr::Index { base, index, .. } => {
                            if self.walk_borrowed_place(*base, live) {
                                return true;
                            }
                            if self.walk_expr(*index, live) {
                                return true;
                            }
                        }
                        Expr::Member { base, member, .. } => {
                            if self.walk_borrowed_place(*base, live) {
                                return true;
                            }
                            if let lang_syntax::syntax::Member::Computed(idx) = member
                                && self.walk_expr(*idx, live)
                            {
                                return true;
                            }
                        }
                        _ => {
                            if self.walk_expr(*left, live) {
                                return true;
                            }
                        }
                    }
                    self.walk_expr(*right, live)
                } else if matches!(op.value.as_str(), "??" | "&&" | "||") {
                    if self.walk_expr(*left, live) {
                        return true;
                    }
                    let base_live = live.clone();
                    let mut right_live = base_live.clone();
                    let right_div = self.walk_expr(*right, &mut right_live);
                    let mut surviving = vec![base_live.clone()];
                    if !right_div {
                        surviving.push(right_live);
                    }
                    self.merge_branches(&base_live, &surviving, live)
                } else {
                    if self.walk_expr(*left, live) {
                        return true;
                    }
                    self.walk_expr(*right, live)
                }
            }
            Expr::Block {
                statements,
                helpers,
            } => {
                for &helper_id in helpers {
                    if let StmtKind::Function(helper_fn) = &self.ast.stmt(helper_id).value.kind
                        && let Some(hbody) = helper_fn.body
                    {
                        let hspan = self.ast.expr(hbody).span;
                        for (_, ref_id) in self.analyzer.program.hir.references_within(hspan) {
                            let def = self.analyzer.program.hir.definition(ref_id);
                            if def.kind == DefinitionKind::Local
                                && !self.is_defined_inside(ref_id, self.ast.stmt(helper_id).span)
                                && let Some(ty) = self.analyzer.program.bindings.get(&ref_id)
                            {
                                self.mark_dup(ty);
                                self.mark_drop(ty);
                            }
                        }
                    }
                }
                let mut block_local = Vec::new();
                let mut block_guarded = BTreeSet::new();
                let mut diverged = false;
                for (i, &stmt_id) in statements.iter().enumerate() {
                    let is_tail = i + 1 == statements.len();
                    match &self.ast.stmt(stmt_id).value.kind {
                        StmtKind::Binding(binding) => {
                            let owning =
                                matches!(binding.storage.mode, Mode::Plain | Mode::New | Mode::Via);
                            if let Some(expr) = binding.value {
                                let v_div = if owning {
                                    self.walk_expr(expr, live)
                                } else {
                                    self.walk_borrowed_place(expr, live)
                                };
                                if v_div {
                                    diverged = true;
                                    break;
                                }
                            }
                            if let Some(fb) = binding.fallback {
                                if owning && let Some(expr) = binding.value {
                                    let val_ty = self.analyzer.ty(self.ast.expr(expr).span);
                                    self.mark_refutable_pattern_mismatch_drops(
                                        binding.pattern,
                                        val_ty,
                                    );
                                }
                                let mut fb_live = live.clone();
                                let fb_div = self.walk_expr(fb, &mut fb_live);
                                if !fb_div {
                                    let base = live.clone();
                                    let _ =
                                        self.merge_branches(&base, &[base.clone(), fb_live], live);
                                }
                            }
                            self.walk_pattern(binding.pattern, owning, live, &mut block_local);
                        }
                        StmtKind::Expr(expr) => {
                            if self.walk_expr(*expr, live) {
                                diverged = true;
                                break;
                            }
                            if !is_tail {
                                self.mark_drop(self.analyzer.ty(self.ast.expr(*expr).span));
                            }
                        }
                        StmtKind::Defer { body: expr, .. } => {
                            if let Some(&t_def) = self
                                .analyzer
                                .program
                                .defer_targets
                                .get(&self.ast.stmt(stmt_id).span)
                            {
                                if block_guarded.insert(t_def) {
                                    *self.guarded_counts.entry(t_def).or_insert(0) += 1;
                                }
                                let mut defer_live = live.clone();
                                let _ = self.walk_expr(*expr, &mut defer_live);
                                // Any binding other than `t_def` consumed by the guarded defer
                                // would be conditionally consumed depending on disarm.
                                for &d in live.iter() {
                                    if d != t_def && !defer_live.contains(&d) {
                                        self.mark_drop_def(d);
                                        self.mark_dup_def(d);
                                    }
                                }
                            } else {
                                let _ = self.walk_expr(*expr, live);
                            }
                        }
                        StmtKind::With(handlers) => {
                            for h in handlers {
                                if self.walk_expr(h.value, live) {
                                    diverged = true;
                                    break;
                                }
                            }
                            if diverged {
                                break;
                            }
                        }
                        StmtKind::WithCall { call, binding } => {
                            if self.walk_expr(*call, live) {
                                diverged = true;
                                break;
                            }
                            if let Some(pat) = binding {
                                self.walk_pattern(*pat, true, live, &mut block_local);
                            }
                        }
                        _ => {}
                    }
                }
                if diverged {
                    self.release_guards(&block_guarded);
                    true
                } else {
                    self.finish_scope(live, &block_local, &block_guarded);
                    false
                }
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                let mut cond_local = Vec::new();
                let mut fail_lives: Vec<BTreeSet<DefinitionId>> = Vec::new();
                for (idx, item) in condition.items.iter().enumerate() {
                    if idx > 0 {
                        // A later condition item may fail after earlier `let` items already bound
                        // owning values, dropping any unconsumed earlier condition bindings.
                        for &d in &cond_local {
                            if live.contains(&d) && !self.is_guarded(d) {
                                self.mark_drop_def(d);
                            }
                        }
                    }
                    match item {
                        lang_syntax::syntax::ConditionItem::Expr(e) => {
                            if self.walk_expr(*e, live) {
                                return true;
                            }
                            let mut fl = live.clone();
                            for &d in &cond_local {
                                fl.remove(&d);
                            }
                            fail_lives.push(fl);
                        }
                        lang_syntax::syntax::ConditionItem::Let {
                            mode,
                            pattern,
                            value,
                            ..
                        } => {
                            let owning = matches!(mode, Mode::Plain | Mode::New | Mode::Via);
                            if owning {
                                if self.walk_expr(*value, live) {
                                    return true;
                                }
                                let val_ty = self.analyzer.ty(self.ast.expr(*value).span);
                                self.mark_refutable_pattern_mismatch_drops(*pattern, val_ty);
                            } else if self.walk_borrowed_place(*value, live) {
                                return true;
                            }
                            let mut fl = live.clone();
                            for &d in &cond_local {
                                fl.remove(&d);
                            }
                            fail_lives.push(fl);
                            self.walk_pattern(*pattern, owning, live, &mut cond_local);
                        }
                    }
                }
                let mut base_live = fail_lives.first().cloned().unwrap_or_else(|| live.clone());
                for fl in &fail_lives {
                    base_live.extend(fl.iter().copied());
                }

                let mut yes_live = live.clone();
                let yes_div = self.walk_expr(*yes, &mut yes_live);
                let mut surviving = Vec::new();
                if !yes_div {
                    for &d in &cond_local {
                        if yes_live.remove(&d) && !self.is_guarded(d) {
                            self.mark_drop_def(d);
                        }
                    }
                    surviving.push(yes_live);
                }

                if let Some(no_expr) = no {
                    for fl in fail_lives {
                        let mut no_live = fl;
                        let no_div = self.walk_expr(*no_expr, &mut no_live);
                        if !no_div {
                            surviving.push(no_live);
                        }
                    }
                } else {
                    surviving.extend(fail_lives);
                }

                self.merge_branches(&base_live, &surviving, live)
            }
            Expr::Per {
                source,
                pattern,
                state,
                body,
                exit,
                ..
            } => {
                let mut loop_local = Vec::new();
                if self.walk_expr(*source, live) {
                    return true;
                }
                let src_ty = self.analyzer.ty(self.ast.expr(*source).span);
                self.mark_container_iter_dup(src_ty);
                if let Some(st) = state
                    && self.walk_expr(st.value, live)
                {
                    return true;
                }
                let before_body = live.clone();
                let mut body_live = before_body.clone();
                if let Some(st) = state {
                    self.walk_pattern(st.pattern, true, &mut body_live, &mut loop_local);
                }
                self.walk_pattern(*pattern, false, &mut body_live, &mut loop_local);
                self.loop_outer_stack.push(before_body.clone());
                self.loop_local_stack
                    .push((loop_local.clone(), self.pending_inputs.len()));
                self.loop_break_lives.push(Vec::new());
                let body_div = self.walk_expr(*body, &mut body_live);
                let break_lives = self.loop_break_lives.pop().unwrap_or_default();
                self.loop_local_stack.pop();
                self.loop_outer_stack.pop();

                if !body_div {
                    for &d in &loop_local {
                        if body_live.remove(&d) && !self.is_guarded(d) {
                            self.mark_drop_def(d);
                        }
                    }
                    for &d in &before_body {
                        if !body_live.contains(&d) {
                            self.mark_drop_def(d);
                            self.mark_dup_def(d);
                        }
                    }
                }
                let mut surviving = break_lives;
                if let Some(exit_expr) = exit {
                    let mut exit_live = before_body.clone();
                    let exit_div = self.walk_expr(*exit_expr, &mut exit_live);
                    if !exit_div {
                        surviving.push(exit_live);
                    }
                } else {
                    surviving.push(before_body.clone());
                }
                self.merge_branches(&before_body, &surviving, live)
            }
            Expr::Loop {
                inits, body, exit, ..
            } => {
                let mut loop_local = Vec::new();
                for init in inits {
                    if self.walk_expr(init.value, live) {
                        return true;
                    }
                }
                let before_body = live.clone();
                let mut body_live = before_body.clone();
                for init in inits {
                    self.walk_pattern(init.pattern, true, &mut body_live, &mut loop_local);
                }
                self.loop_outer_stack.push(before_body.clone());
                self.loop_local_stack
                    .push((loop_local.clone(), self.pending_inputs.len()));
                self.loop_break_lives.push(Vec::new());
                let body_div = self.walk_expr(*body, &mut body_live);
                let break_lives = self.loop_break_lives.pop().unwrap_or_default();
                self.loop_local_stack.pop();
                self.loop_outer_stack.pop();

                if !body_div {
                    for &d in &loop_local {
                        if body_live.remove(&d) && !self.is_guarded(d) {
                            self.mark_drop_def(d);
                        }
                    }
                    for &d in &before_body {
                        if !body_live.contains(&d) {
                            self.mark_drop_def(d);
                            self.mark_dup_def(d);
                        }
                    }
                }
                let mut surviving = break_lives;
                if !body_div {
                    surviving.push(body_live);
                }
                if let Some(exit_expr) = exit {
                    let mut exit_live = before_body.clone();
                    let exit_div = self.walk_expr(*exit_expr, &mut exit_live);
                    if !exit_div {
                        surviving.push(exit_live);
                    }
                }
                self.merge_branches(&before_body, &surviving, live)
            }
            Expr::ArrayComp {
                pattern,
                source,
                body,
                ..
            } => {
                if self.walk_expr(*source, live) {
                    return true;
                }
                let src_ty = self.analyzer.ty(self.ast.expr(*source).span);
                self.mark_container_iter_dup(src_ty);
                let before_body = live.clone();
                let mut body_live = before_body.clone();
                let mut local = Vec::new();
                self.walk_pattern(*pattern, false, &mut body_live, &mut local);
                let body_div = self.walk_expr(*body, &mut body_live);
                if !body_div {
                    for &d in &before_body {
                        if !body_live.contains(&d) {
                            self.mark_drop_def(d);
                            self.mark_dup_def(d);
                        }
                    }
                }
                false
            }
            Expr::MapComp {
                pattern,
                source,
                key,
                value,
                ..
            } => {
                if self.walk_expr(*source, live) {
                    return true;
                }
                let src_ty = self.analyzer.ty(self.ast.expr(*source).span);
                self.mark_container_iter_dup(src_ty);
                self.mark_drop(self.analyzer.ty(self.ast.expr(*key).span));
                self.mark_drop(self.analyzer.ty(self.ast.expr(*value).span));
                let before_body = live.clone();
                let mut body_live = before_body.clone();
                let mut local = Vec::new();
                self.walk_pattern(*pattern, false, &mut body_live, &mut local);
                let d1 = self.walk_expr(*key, &mut body_live);
                let d2 = if d1 {
                    true
                } else {
                    self.walk_expr(*value, &mut body_live)
                };
                if !d2 {
                    for &d in &before_body {
                        if !body_live.contains(&d) {
                            self.mark_drop_def(d);
                            self.mark_dup_def(d);
                        }
                    }
                }
                false
            }
            Expr::MappedRecord {
                pattern,
                iterable,
                key,
                value,
                ..
            } => {
                if self.walk_expr(*iterable, live) {
                    return true;
                }
                let before_body = live.clone();
                let mut body_live = before_body.clone();
                let mut local = Vec::new();
                self.walk_pattern(*pattern, false, &mut body_live, &mut local);
                let d1 = self.walk_expr(*key, &mut body_live);
                let d2 = if d1 {
                    true
                } else {
                    self.walk_expr(*value, &mut body_live)
                };
                if !d2 {
                    for &d in &before_body {
                        if !body_live.contains(&d) {
                            self.mark_drop_def(d);
                            self.mark_dup_def(d);
                        }
                    }
                }
                false
            }
            Expr::MappedTuple {
                pattern,
                iterable,
                value,
                ..
            } => {
                if self.walk_expr(*iterable, live) {
                    return true;
                }
                let before_body = live.clone();
                let mut body_live = before_body.clone();
                let mut local = Vec::new();
                self.walk_pattern(*pattern, false, &mut body_live, &mut local);
                let body_div = self.walk_expr(*value, &mut body_live);
                if !body_div {
                    for &d in &before_body {
                        if !body_live.contains(&d) {
                            self.mark_drop_def(d);
                            self.mark_dup_def(d);
                        }
                    }
                }
                false
            }
            Expr::RecurJump { args } => {
                for arg in args {
                    if self.walk_expr(arg.value, live) {
                        return true;
                    }
                }
                self.mark_interrupted_loop_inputs();
                if let Some(outer) = self.loop_outer_stack.last().cloned() {
                    for &d in live.iter() {
                        if !outer.contains(&d) && !self.is_guarded(d) {
                            self.mark_drop_def(d);
                        }
                    }
                    for &d in &outer {
                        if !live.contains(&d) {
                            self.mark_drop_def(d);
                            self.mark_dup_def(d);
                        }
                    }
                } else {
                    self.mark_unguarded_live_drops(live);
                }
                live.clear();
                true
            }
            Expr::Match {
                mode, value, arms, ..
            } => {
                let owning = matches!(mode, Mode::Plain | Mode::Via | Mode::New);
                if owning {
                    if self.walk_expr(*value, live) {
                        return true;
                    }
                } else if self.walk_borrowed_place(*value, live) {
                    return true;
                }
                let base_live = live.clone();
                let mut surviving = Vec::new();
                for arm in arms {
                    arm.for_each_case(&mut |pat, guard, body| {
                        let mut arm_live = base_live.clone();
                        let mut arm_local = Vec::new();
                        self.walk_pattern(pat, owning, &mut arm_live, &mut arm_local);
                        if let Some(g) = guard {
                            let before_guard = arm_live.clone();
                            let g_div = self.walk_condition(g, &mut arm_live, &mut arm_local);
                            for &d in &base_live {
                                if before_guard.contains(&d) && !arm_live.contains(&d) {
                                    self.mark_drop_def(d);
                                    self.mark_dup_def(d);
                                }
                            }
                            if g_div {
                                return;
                            }
                        }
                        let arm_div = self.walk_expr(body, &mut arm_live);
                        if !arm_div {
                            for &d in &arm_local {
                                if arm_live.remove(&d) && !self.is_guarded(d) {
                                    self.mark_drop_def(d);
                                }
                            }
                            surviving.push(arm_live);
                        }
                    });
                }
                self.merge_branches(&base_live, &surviving, live)
            }
            Expr::GuardMatch { arms, .. } => {
                let base_live = live.clone();
                let mut surviving = Vec::new();
                for arm in arms {
                    let mut arm_live = base_live.clone();
                    let mut arm_local = Vec::new();
                    let arm_div = match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(body) => {
                            self.walk_expr(*body, &mut arm_live)
                        }
                        lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                            if self.walk_condition(condition, &mut arm_live, &mut arm_local) {
                                true
                            } else {
                                self.walk_expr(*body, &mut arm_live)
                            }
                        }
                    };
                    if !arm_div {
                        for &d in &arm_local {
                            if arm_live.remove(&d) && !self.is_guarded(d) {
                                self.mark_drop_def(d);
                            }
                        }
                        surviving.push(arm_live);
                    }
                }
                self.merge_branches(&base_live, &surviving, live)
            }
            Expr::Member { base, member, .. } => {
                self.mark_dup(self.analyzer.ty(node.span));
                self.mark_drop(self.analyzer.ty(self.ast.expr(*base).span));
                if self.walk_expr(*base, live) {
                    return true;
                }
                if let lang_syntax::syntax::Member::Computed(idx) = member {
                    return self.walk_expr(*idx, live);
                }
                false
            }
            Expr::Raw { base, .. } => {
                self.mark_dup(self.analyzer.ty(node.span));
                self.mark_drop(self.analyzer.ty(self.ast.expr(*base).span));
                self.walk_expr(*base, live)
            }
            Expr::Derive {
                base, draft, body, ..
            } => {
                if self.walk_expr(*base, live) {
                    return true;
                }
                let mut local = Vec::new();
                if let Some(id) = self.analyzer.definition(draft.span) {
                    self.record_binding(id, &Storage::default(), true, live, &mut local);
                }
                let d = self.walk_expr(*body, live);
                if !d {
                    for &def_id in &local {
                        if live.remove(&def_id) && !self.is_guarded(def_id) {
                            self.mark_drop_def(def_id);
                        }
                    }
                }
                d
            }
            Expr::DynamicMember { member, args, .. } => {
                if self.walk_expr(*member, live) {
                    return true;
                }
                for arg in args.iter().flatten() {
                    let arg_div = if matches!(arg.mode, Mode::Ref | Mode::Mut | Mode::Shared) {
                        self.walk_borrowed_place(arg.value, live)
                    } else {
                        self.walk_expr(arg.value, live)
                    };
                    if arg_div {
                        return true;
                    }
                }
                false
            }
            Expr::Range { start, end, .. } => {
                if let Some(s) = start
                    && self.walk_expr(*s, live)
                {
                    return true;
                }
                if let Some(e) = end {
                    return self.walk_expr(*e, live);
                }
                false
            }
            Expr::Interpolated(parts) => {
                for part in parts {
                    if let lang_syntax::syntax::StringPart::Interpolation(e) = part
                        && self.walk_expr(*e, live)
                    {
                        return true;
                    }
                }
                false
            }
            Expr::Index { base, index, .. } => {
                match self.analyzer.ty(self.ast.expr(*base).span) {
                    Ty::Array(item) | Ty::Map(_, item) => self.mark_dup(&item.ty),
                    _ => self.mark_dup(self.analyzer.ty(node.span)),
                }
                if self.walk_borrowed_place(*base, live) {
                    return true;
                }
                self.walk_expr(*index, live)
            }
            Expr::Tuple(items) | Expr::Array(items) => {
                self.walk_members(items.iter().copied(), live)
            }
            Expr::Record { fields, spread, .. } => {
                if let Some(spread_id) = spread
                    && let Ty::Record(rfields, _) =
                        self.analyzer.ty(self.ast.expr(*spread_id).span).base_ty()
                {
                    for f in fields {
                        if let Some(rf) = rfields.get(&f.name.value) {
                            self.mark_drop(&rf.ty);
                        }
                    }
                }

                // Shorthand fields read a binding without an ExprId. As in
                // lowering, evaluate the spread after all explicit fields.
                let prior = self.pending_inputs.len();
                let diverged = fields.iter().enumerate().any(|(index, field)| {
                    let reserve = index + 1 < fields.len() || spread.is_some();
                    if let Some(expr) = field.explicit_value() {
                        if self.walk_expr(expr, live) {
                            return true;
                        }
                        if reserve {
                            self.reserve_input(expr);
                        }
                    } else if let Some(id) = self.analyzer.definition(field.name.span) {
                        self.consume_def(id, live);
                        if reserve
                            && !self.is_guarded(id)
                            && let Some(indices) = self.tracked.get(&id)
                        {
                            self.pending_inputs.extend(indices);
                        }
                    }
                    false
                }) || spread.is_some_and(|expr| self.walk_expr(expr, live));
                self.pending_inputs.truncate(prior);
                diverged
            }
            Expr::Map(entries) => {
                self.walk_members(entries.iter().flat_map(|&(key, value)| [key, value]), live)
            }
            Expr::Call { callee, args } => {
                if let Some(callee_def) = self.analyzer.definition(self.ast.expr(*callee).span)
                    && self.analyzer.program.hir.intrinsic(callee_def)
                        == Some(lang_hir::Intrinsic::ArrayTruncate)
                    && let Some(first_arg) = args.first()
                    && let Ty::Array(member) = self
                        .analyzer
                        .ty(self.ast.expr(first_arg.value).span)
                        .erased_base()
                {
                    self.mark_drop(&member.ty);
                }
                if self.walk_expr(*callee, live) {
                    return true;
                }
                self.walk_call_inputs(args, live)
            }
            Expr::Wrap { args, .. } => self.walk_call_inputs(args, live),
            Expr::Pipeline {
                value,
                mode,
                target,
                propagate,
                ..
            } => {
                let v_div = if matches!(mode, Mode::Ref | Mode::Mut | Mode::Shared) {
                    self.walk_borrowed_place(*value, live)
                } else {
                    self.walk_expr(*value, live)
                };
                if v_div {
                    return true;
                }
                let prior = self.pending_inputs.len();
                if matches!(mode, Mode::Plain | Mode::New | Mode::Via) {
                    self.reserve_input(*value);
                }
                let diverged = self.walk_expr(*target, live);
                self.pending_inputs.truncate(prior);
                if diverged {
                    return true;
                }
                // Propagation on the pipe itself happens after the call.
                if propagate.is_some() {
                    self.mark_unguarded_live_drops(live);
                }
                false
            }
            Expr::Transfer { kind, value } => {
                if let Some(expr) = value
                    && self.walk_expr(*expr, live)
                {
                    return true;
                }
                match kind {
                    lang_syntax::syntax::Transfer::Return => {
                        self.mark_unguarded_live_drops(live);
                    }
                    lang_syntax::syntax::Transfer::Leave => {
                        self.mark_interrupted_loop_inputs();
                        if let Some((locals, _)) = self.loop_local_stack.last().cloned() {
                            for d in locals {
                                if live.remove(&d) && !self.is_guarded(d) {
                                    self.mark_drop_def(d);
                                }
                            }
                        }
                        if let Some(breaks) = self.loop_break_lives.last_mut() {
                            breaks.push(live.clone());
                        }
                    }
                    lang_syntax::syntax::Transfer::Onward => {
                        self.mark_interrupted_loop_inputs();
                        if let Some((locals, _)) = self.loop_local_stack.last().cloned() {
                            for d in locals {
                                if live.remove(&d) && !self.is_guarded(d) {
                                    self.mark_drop_def(d);
                                }
                            }
                        }
                        if let Some(before) = self.loop_outer_stack.last().cloned() {
                            for d in before {
                                if !live.contains(&d) {
                                    self.mark_drop_def(d);
                                    self.mark_dup_def(d);
                                }
                            }
                        }
                    }
                }
                live.clear();
                true
            }
            Expr::TailJump { args, .. } => {
                if self.walk_call_inputs(args, live) {
                    return true;
                }
                self.mark_unguarded_live_drops(live);
                live.clear();
                true
            }
            Expr::In { value, target, .. } => {
                if self.walk_expr(*value, live) {
                    return true;
                }
                match target {
                    lang_syntax::syntax::InTarget::Expr(target_expr) => {
                        self.walk_expr(*target_expr, live)
                    }
                    lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                        if let Some(lo) = start
                            && self.walk_expr(*lo, live)
                        {
                            return true;
                        }
                        if let Some(hi) = end {
                            return self.walk_expr(*hi, live);
                        }
                        false
                    }
                }
            }
            Expr::Closure { body, .. } => {
                let body_span = self.ast.expr(*body).span;
                for (_, ref_id) in self.analyzer.program.hir.references_within(body_span) {
                    let def = self.analyzer.program.hir.definition(ref_id);
                    if def.kind == DefinitionKind::Local
                        && (def.name.span.start < node.span.start
                            || def.name.span.end > node.span.end)
                        && let Some(ty) = self.analyzer.program.bindings.get(&ref_id)
                    {
                        self.mark_dup(ty);
                        self.mark_drop(ty);
                    }
                }
                false
            }
            _ => false,
        }
    }
}
