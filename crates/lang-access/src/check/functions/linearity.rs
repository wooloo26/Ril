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
            local_generics: BTreeMap::new(),
        };

        let mut param_defs: BTreeMap<DefinitionId, (Mode, BTreeSet<usize>)> = BTreeMap::new();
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
                            walker.local_generics.insert(def_id, indices.clone());
                        }
                        param_defs.insert(def_id, (p.mode, indices));
                    }
                }
            }
        }

        let reads = walker.walk_expr(body);
        for (def_id, (mode, indices)) in &param_defs {
            let count = reads.get(def_id).copied().unwrap_or(0);
            if matches!(mode, Mode::Plain | Mode::New | Mode::Via) {
                if count == 0 {
                    walker.forbids_drop.extend(indices.iter().copied());
                } else if count > 1 {
                    walker.forbids_dup.extend(indices.iter().copied());
                }
            }
        }
        for (def_id, indices) in &walker.local_generics {
            if reads.get(def_id).copied().unwrap_or(0) > 1 {
                walker.forbids_dup.extend(indices.iter().copied());
            }
        }

        let mut forbids_suspend = BTreeSet::new();
        let has_ctl = summary
            .effects
            .iter()
            .any(|eff| self.program.effect_has_ctl(eff));
        if has_ctl {
            for (mode, indices) in param_defs.values() {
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
    local_generics: BTreeMap<DefinitionId, BTreeSet<usize>>,
}

impl GenericLinearityWalker<'_> {
    fn collect_generic_indices(&self, ty: &Ty) -> BTreeSet<usize> {
        let mut params = BTreeSet::new();
        self.analyzer.program.collect_type_params(ty, &mut params);
        params
            .into_iter()
            .filter_map(|pid| self.generic_index.get(&pid).copied())
            .collect()
    }

    fn mark_drop(&mut self, ty: &Ty) {
        self.forbids_drop.extend(self.collect_generic_indices(ty));
    }

    fn mark_dup(&mut self, ty: &Ty) {
        self.forbids_dup.extend(self.collect_generic_indices(ty));
    }

    fn record_local_binding(&mut self, id: DefinitionId) {
        if let Some(ty) = self.analyzer.program.bindings.get(&id) {
            let set = self.collect_generic_indices(ty);
            if !set.is_empty() {
                self.local_generics.insert(id, set);
            }
        }
    }

    fn is_defined_inside(&self, def_id: DefinitionId, span: Span) -> bool {
        let dspan = self.analyzer.program.hir.definition(def_id).name.span;
        dspan.file == span.file && dspan.start >= span.start && dspan.end <= span.end
    }

    fn mark_outer_drop_if_absent(
        &mut self,
        branch: &BTreeMap<DefinitionId, usize>,
        other: Option<&BTreeMap<DefinitionId, usize>>,
        branch_span: Span,
    ) {
        for &def_id in branch.keys() {
            if other.is_some_and(|o| o.contains_key(&def_id)) {
                continue;
            }
            if !self.is_defined_inside(def_id, branch_span)
                && self.local_generics.contains_key(&def_id)
                && let Some(ty) = self.analyzer.program.bindings.get(&def_id)
            {
                self.mark_drop(ty);
            }
        }
    }

    fn walk_pattern(&mut self, pat: PatternId) {
        let node = self.ast.pattern(pat);
        match &node.value {
            Pattern::Wildcard => self.mark_drop(self.analyzer.ty(node.span)),
            Pattern::Rest(None) => {
                if let Some(skipped) = self.analyzer.program.rest_pattern_skipped.get(&node.span) {
                    for ty in skipped {
                        self.mark_drop(ty);
                    }
                }
            }
            Pattern::Binding(_, name) => {
                if let Some(id) = self.analyzer.definition(name.span) {
                    self.record_local_binding(id);
                }
            }
            Pattern::DynamicConstructor {
                payload: Some(p), ..
            } => {
                self.walk_pattern(*p);
            }
            Pattern::Tuple(items)
            | Pattern::Wrap(_, items)
            | Pattern::Or(items)
            | Pattern::Constructor(_, Some(items))
            | Pattern::Slice {
                elements: items, ..
            } => {
                for &item in items {
                    self.walk_pattern(item);
                }
            }
            Pattern::Record { fields, rest } => {
                for field in fields {
                    if let Some(p) = field.pattern {
                        self.walk_pattern(p);
                    } else if let Some(id) = self.analyzer.definition(field.name.span) {
                        self.record_local_binding(id);
                    }
                }
                if let Some(rest_name) = rest.binding()
                    && let Some(id) = self.analyzer.definition(rest_name.span)
                {
                    self.record_local_binding(id);
                }
            }
            Pattern::Subset { binding, .. }
            | Pattern::Typed {
                pattern: binding, ..
            } => self.walk_pattern(*binding),
            _ => {}
        }
    }

    fn walk_condition(
        &mut self,
        condition: &lang_syntax::syntax::Condition,
        reads: &mut BTreeMap<DefinitionId, usize>,
    ) {
        for item in &condition.items {
            match item {
                lang_syntax::syntax::ConditionItem::Expr(e) => {
                    merge_read_sum(reads, self.walk_expr(*e));
                }
                lang_syntax::syntax::ConditionItem::Let { pattern, value, .. } => {
                    merge_read_sum(reads, self.walk_expr(*value));
                    self.walk_pattern(*pattern);
                }
            }
        }
    }

    fn mark_all_outer_unconsumed_drops(
        &mut self,
        consumed: &BTreeMap<DefinitionId, usize>,
        span: Span,
    ) {
        let candidates: Vec<DefinitionId> = self.local_generics.keys().copied().collect();
        for def_id in candidates {
            if !consumed.contains_key(&def_id)
                && !self.is_defined_inside(def_id, span)
                && let Some(ty) = self.analyzer.program.bindings.get(&def_id)
            {
                self.mark_drop(ty);
            }
        }
    }

    fn walk_expr(&mut self, id: ExprId) -> BTreeMap<DefinitionId, usize> {
        let node = self.ast.expr(id);
        let mut reads = BTreeMap::new();
        match &node.value {
            Expr::Path(path) => {
                if let Some(def_id) = self.analyzer.definition(path.span) {
                    *reads.entry(def_id).or_insert(0) += 1;
                }
            }
            Expr::Unary { value, .. } | Expr::Cast { value, .. } | Expr::Meta(value) => {
                reads = self.walk_expr(*value);
            }
            Expr::Binary { op, left, right } => {
                if op.value == "=" {
                    self.mark_drop(self.analyzer.ty(self.ast.expr(*left).span));
                    // Only walk subexpressions of the LHS (e.g. index/base), not a direct `var` target write.
                    match &self.ast.expr(*left).value {
                        Expr::Path(_) => {}
                        Expr::Index { base, index, .. } => {
                            if !matches!(self.ast.expr(*base).value, Expr::Path(_)) {
                                merge_read_sum(&mut reads, self.walk_expr(*base));
                            }
                            merge_read_sum(&mut reads, self.walk_expr(*index));
                        }
                        Expr::Member { base, member, .. } => {
                            if !matches!(self.ast.expr(*base).value, Expr::Path(_)) {
                                merge_read_sum(&mut reads, self.walk_expr(*base));
                            }
                            if let lang_syntax::syntax::Member::Computed(idx) = member {
                                merge_read_sum(&mut reads, self.walk_expr(*idx));
                            }
                        }
                        _ => merge_read_sum(&mut reads, self.walk_expr(*left)),
                    }
                    merge_read_sum(&mut reads, self.walk_expr(*right));
                } else if matches!(op.value.as_str(), "??" | "&&" | "||") {
                    merge_read_sum(&mut reads, self.walk_expr(*left));
                    let right_reads = self.walk_expr(*right);
                    let right_span = self.ast.expr(*right).span;
                    self.mark_outer_drop_if_absent(&right_reads, None, right_span);
                    merge_read_sum(&mut reads, right_reads);
                } else {
                    merge_read_sum(&mut reads, self.walk_expr(*left));
                    merge_read_sum(&mut reads, self.walk_expr(*right));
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
                for (i, &stmt_id) in statements.iter().enumerate() {
                    let is_tail = i + 1 == statements.len();
                    match &self.ast.stmt(stmt_id).value.kind {
                        StmtKind::Binding(binding) => {
                            if let Some(expr) = binding.value {
                                merge_read_sum(&mut reads, self.walk_expr(expr));
                            }
                            self.walk_pattern(binding.pattern);
                            if let Some(fb) = binding.fallback {
                                let fb_reads = self.walk_expr(fb);
                                let fb_span = self.ast.expr(fb).span;
                                let mut combined = reads.clone();
                                merge_read_sum(&mut combined, fb_reads.clone());
                                self.mark_all_outer_unconsumed_drops(&combined, fb_span);
                                self.mark_outer_drop_if_absent(&fb_reads, None, fb_span);
                                merge_read_sum(&mut reads, fb_reads);
                            }
                        }
                        StmtKind::Expr(expr) => {
                            merge_read_sum(&mut reads, self.walk_expr(*expr));
                            if !is_tail {
                                self.mark_drop(self.analyzer.ty(self.ast.expr(*expr).span));
                            }
                        }
                        StmtKind::Defer { body: expr, .. } => {
                            merge_read_sum(&mut reads, self.walk_expr(*expr));
                        }
                        StmtKind::With(handlers) => {
                            for h in handlers {
                                merge_read_sum(&mut reads, self.walk_expr(h.value));
                            }
                        }
                        StmtKind::WithCall { call, binding } => {
                            merge_read_sum(&mut reads, self.walk_expr(*call));
                            if let Some(pat) = binding {
                                self.walk_pattern(*pat);
                            }
                        }
                        _ => {}
                    }
                }
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                self.walk_condition(condition, &mut reads);
                let mut branch_reads = self.walk_expr(*yes);
                let yes_span = self.ast.expr(*yes).span;
                if let Some(no_expr) = no {
                    let no_reads = self.walk_expr(*no_expr);
                    let no_span = self.ast.expr(*no_expr).span;
                    self.mark_outer_drop_if_absent(&branch_reads, Some(&no_reads), yes_span);
                    self.mark_outer_drop_if_absent(&no_reads, Some(&branch_reads), no_span);
                    merge_read_max(&mut branch_reads, no_reads);
                } else {
                    self.mark_outer_drop_if_absent(&branch_reads, None, yes_span);
                }
                merge_read_sum(&mut reads, branch_reads);
            }
            Expr::RecurLoop {
                inits, body, exit, ..
            } => {
                for init in inits {
                    merge_read_sum(&mut reads, self.walk_expr(init.value));
                    if init.is_iter {
                        let src_ty = self.analyzer.ty(self.ast.expr(init.value).span);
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
                    self.walk_pattern(init.pattern);
                }
                let loop_reads = self.walk_expr(*body);
                for &def_id in loop_reads.keys() {
                    if !self.is_defined_inside(def_id, node.span)
                        && self.local_generics.contains_key(&def_id)
                        && let Some(ty) = self.analyzer.program.bindings.get(&def_id)
                    {
                        self.mark_drop(ty);
                        self.mark_dup(ty);
                    }
                }
                merge_read_sum(&mut reads, loop_reads);
                if let Some(exit) = exit {
                    merge_read_sum(&mut reads, self.walk_expr(*exit));
                }
            }
            Expr::ArrayComp {
                pattern,
                source,
                body,
                ..
            } => {
                merge_read_sum(&mut reads, self.walk_expr(*source));
                let src_ty = self.analyzer.ty(self.ast.expr(*source).span);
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
                self.walk_pattern(*pattern);
                let loop_reads = self.walk_expr(*body);
                for &def_id in loop_reads.keys() {
                    if !self.is_defined_inside(def_id, node.span)
                        && self.local_generics.contains_key(&def_id)
                        && let Some(ty) = self.analyzer.program.bindings.get(&def_id)
                    {
                        self.mark_drop(ty);
                        self.mark_dup(ty);
                    }
                }
                merge_read_sum(&mut reads, loop_reads);
            }
            Expr::MapComp {
                pattern,
                source,
                key,
                value,
                ..
            } => {
                merge_read_sum(&mut reads, self.walk_expr(*source));
                let src_ty = self.analyzer.ty(self.ast.expr(*source).span);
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
                self.mark_drop(self.analyzer.ty(self.ast.expr(*key).span));
                self.mark_drop(self.analyzer.ty(self.ast.expr(*value).span));
                self.walk_pattern(*pattern);
                let mut loop_reads = self.walk_expr(*key);
                merge_read_sum(&mut loop_reads, self.walk_expr(*value));
                for &def_id in loop_reads.keys() {
                    if !self.is_defined_inside(def_id, node.span)
                        && self.local_generics.contains_key(&def_id)
                        && let Some(ty) = self.analyzer.program.bindings.get(&def_id)
                    {
                        self.mark_drop(ty);
                        self.mark_dup(ty);
                    }
                }
                merge_read_sum(&mut reads, loop_reads);
            }
            Expr::MappedRecord {
                pattern,
                iterable,
                key,
                value,
                ..
            } => {
                merge_read_sum(&mut reads, self.walk_expr(*iterable));
                self.walk_pattern(*pattern);
                let mut loop_reads = self.walk_expr(*key);
                merge_read_sum(&mut loop_reads, self.walk_expr(*value));
                for &def_id in loop_reads.keys() {
                    if !self.is_defined_inside(def_id, node.span)
                        && self.local_generics.contains_key(&def_id)
                        && let Some(ty) = self.analyzer.program.bindings.get(&def_id)
                    {
                        self.mark_drop(ty);
                        self.mark_dup(ty);
                    }
                }
                merge_read_sum(&mut reads, loop_reads);
            }
            Expr::MappedTuple {
                pattern,
                iterable,
                value,
                ..
            } => {
                merge_read_sum(&mut reads, self.walk_expr(*iterable));
                self.walk_pattern(*pattern);
                let loop_reads = self.walk_expr(*value);
                for &def_id in loop_reads.keys() {
                    if !self.is_defined_inside(def_id, node.span)
                        && self.local_generics.contains_key(&def_id)
                        && let Some(ty) = self.analyzer.program.bindings.get(&def_id)
                    {
                        self.mark_drop(ty);
                        self.mark_dup(ty);
                    }
                }
                merge_read_sum(&mut reads, loop_reads);
            }
            Expr::RecurJump { args } => {
                for arg in args {
                    merge_read_sum(&mut reads, self.walk_expr(arg.value));
                }
            }
            Expr::Match { value, arms, .. } => {
                merge_read_sum(&mut reads, self.walk_expr(*value));
                let mut per_arm: Vec<(BTreeMap<DefinitionId, usize>, Span)> = Vec::new();
                for arm in arms {
                    arm.for_each_case(&mut |pat, guard, body| {
                        self.walk_pattern(pat);
                        let mut one = BTreeMap::new();
                        if let Some(g) = guard {
                            self.walk_condition(g, &mut one);
                        }
                        merge_read_sum(&mut one, self.walk_expr(body));
                        per_arm.push((one, self.ast.expr(body).span));
                    });
                }
                let mut arm_reads = BTreeMap::new();
                for (i, (ri, _)) in per_arm.iter().enumerate() {
                    for (j, (rj, span_j)) in per_arm.iter().enumerate() {
                        if i != j {
                            self.mark_outer_drop_if_absent(rj, Some(ri), *span_j);
                        }
                    }
                }
                for (one, _) in per_arm {
                    merge_read_max(&mut arm_reads, one);
                }
                merge_read_sum(&mut reads, arm_reads);
            }
            Expr::GuardMatch { arms, .. } => {
                let mut per_arm: Vec<(BTreeMap<DefinitionId, usize>, Span)> = Vec::new();
                for arm in arms {
                    let mut one = BTreeMap::new();
                    let arm_span = match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(body) => {
                            merge_read_sum(&mut one, self.walk_expr(*body));
                            self.ast.expr(*body).span
                        }
                        lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                            self.walk_condition(condition, &mut one);
                            merge_read_sum(&mut one, self.walk_expr(*body));
                            self.ast.expr(*body).span
                        }
                    };
                    per_arm.push((one, arm_span));
                }
                let mut arm_reads = BTreeMap::new();
                for (i, (ri, _)) in per_arm.iter().enumerate() {
                    for (j, (rj, span_j)) in per_arm.iter().enumerate() {
                        if i != j {
                            self.mark_outer_drop_if_absent(rj, Some(ri), *span_j);
                        }
                    }
                }
                for (one, _) in per_arm {
                    merge_read_max(&mut arm_reads, one);
                }
                merge_read_sum(&mut reads, arm_reads);
            }
            Expr::Member { base, member, .. } => {
                self.mark_dup(self.analyzer.ty(node.span));
                self.mark_drop(self.analyzer.ty(self.ast.expr(*base).span));
                merge_read_sum(&mut reads, self.walk_expr(*base));
                if let lang_syntax::syntax::Member::Computed(idx) = member {
                    merge_read_sum(&mut reads, self.walk_expr(*idx));
                }
            }
            Expr::Raw { base, .. } => {
                self.mark_dup(self.analyzer.ty(node.span));
                self.mark_drop(self.analyzer.ty(self.ast.expr(*base).span));
                merge_read_sum(&mut reads, self.walk_expr(*base));
            }
            Expr::Derive {
                base, draft, body, ..
            } => {
                merge_read_sum(&mut reads, self.walk_expr(*base));
                if let Some(id) = self.analyzer.definition(draft.span) {
                    self.record_local_binding(id);
                }
                merge_read_sum(&mut reads, self.walk_expr(*body));
            }
            Expr::DynamicMember { member, args, .. } => {
                merge_read_sum(&mut reads, self.walk_expr(*member));
                for arg in args.iter().flatten() {
                    merge_read_sum(&mut reads, self.walk_expr(arg.value));
                }
            }
            Expr::Range { start, end, .. } => {
                if let Some(s) = start {
                    merge_read_sum(&mut reads, self.walk_expr(*s));
                }
                if let Some(e) = end {
                    merge_read_sum(&mut reads, self.walk_expr(*e));
                }
            }
            Expr::Interpolated(parts) => {
                for part in parts {
                    if let lang_syntax::syntax::StringPart::Interpolation(e) = part {
                        merge_read_sum(&mut reads, self.walk_expr(*e));
                    }
                }
            }
            Expr::Index { base, index, .. } => {
                match self.analyzer.ty(self.ast.expr(*base).span) {
                    Ty::Array(item) | Ty::Map(_, item) => self.mark_dup(&item.ty),
                    _ => self.mark_dup(self.analyzer.ty(node.span)),
                }
                // Indexing observes `base` without consuming or duplicating a direct binding.
                if !matches!(self.ast.expr(*base).value, Expr::Path(_)) {
                    merge_read_sum(&mut reads, self.walk_expr(*base));
                }
                merge_read_sum(&mut reads, self.walk_expr(*index));
            }
            Expr::Tuple(items) | Expr::Array(items) => {
                for &item in items {
                    merge_read_sum(&mut reads, self.walk_expr(item));
                }
            }
            Expr::Record { fields, spread, .. } => {
                for f in fields {
                    if let Some(expr) = f.value {
                        merge_read_sum(&mut reads, self.walk_expr(expr));
                    } else if let Some(def_id) = self.analyzer.definition(f.name.span) {
                        *reads.entry(def_id).or_insert(0) += 1;
                    }
                }
                if let Some(spread_id) = spread {
                    merge_read_sum(&mut reads, self.walk_expr(*spread_id));
                }
            }
            Expr::Map(entries) => {
                for &(k, v) in entries {
                    merge_read_sum(&mut reads, self.walk_expr(k));
                    merge_read_sum(&mut reads, self.walk_expr(v));
                }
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
                merge_read_sum(&mut reads, self.walk_expr(*callee));
                for arg in args {
                    merge_read_sum(&mut reads, self.walk_expr(arg.value));
                }
            }
            Expr::Wrap { args, .. } => {
                for arg in args {
                    merge_read_sum(&mut reads, self.walk_expr(arg.value));
                }
            }
            Expr::Pipeline { value, target, .. } => {
                merge_read_sum(&mut reads, self.walk_expr(*value));
                merge_read_sum(&mut reads, self.walk_expr(*target));
            }
            Expr::Transfer { value, .. } => {
                if let Some(expr) = value {
                    merge_read_sum(&mut reads, self.walk_expr(*expr));
                }
                self.mark_all_outer_unconsumed_drops(&reads, node.span);
            }
            Expr::TailJump { args, .. } => {
                for arg in args {
                    merge_read_sum(&mut reads, self.walk_expr(arg.value));
                }
                self.mark_all_outer_unconsumed_drops(&reads, node.span);
            }
            Expr::In { value, target, .. } => {
                merge_read_sum(&mut reads, self.walk_expr(*value));
                match target {
                    lang_syntax::syntax::InTarget::Expr(target_expr) => {
                        merge_read_sum(&mut reads, self.walk_expr(*target_expr));
                    }
                    lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                        if let Some(lo) = start {
                            merge_read_sum(&mut reads, self.walk_expr(*lo));
                        }
                        if let Some(hi) = end {
                            merge_read_sum(&mut reads, self.walk_expr(*hi));
                        }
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
            }
            _ => {}
        }
        reads
    }
}

fn merge_read_sum(dst: &mut BTreeMap<DefinitionId, usize>, src: BTreeMap<DefinitionId, usize>) {
    for (k, v) in src {
        *dst.entry(k).or_insert(0) += v;
    }
}

fn merge_read_max(dst: &mut BTreeMap<DefinitionId, usize>, src: BTreeMap<DefinitionId, usize>) {
    for (k, v) in src {
        let entry = dst.entry(k).or_insert(0);
        *entry = (*entry).max(v);
    }
}
