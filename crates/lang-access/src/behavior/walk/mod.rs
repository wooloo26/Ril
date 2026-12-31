mod expr;
mod stmt;

use std::collections::{BTreeMap, BTreeSet};

use lang_hir::{DefinitionId, DefinitionKind, Intrinsic, Program, Resolution};
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{Ast, Expr, ExprId, StmtId, StmtKind};
use lang_ty::Ty;

use super::{
    BFact, BKind, Collector, DirectBehaviorSite, Owner, RuleOrigin, WalkCtx, WitnessCause,
};
use crate::horn;

impl<'a> Collector<'a> {
    pub(in crate::behavior) fn ast(&self, file: FileId) -> &'a Ast {
        &self.program.hir.file(file).ast
    }

    pub(in crate::behavior) fn resolve_def(&self, span: Span) -> Option<DefinitionId> {
        self.program
            .hir
            .resolve(span)
            .and_then(Resolution::definition)
    }

    pub(in crate::behavior) fn push_rule(&mut self, rule: horn::Rule<BFact>, origin: RuleOrigin) {
        self.rules.push(rule);
        self.origins.push(origin);
    }

    pub(in crate::behavior) fn seed(&mut self, owner: Owner, kind: BKind, origin: RuleOrigin) {
        self.push_rule(
            horn::Rule {
                premises: Vec::new(),
                conclusion: BFact { owner, kind },
            },
            origin,
        );
    }

    pub(in crate::behavior) fn seed_in_ctx(
        &mut self,
        ctx: &WalkCtx,
        kind: BKind,
        origin: RuleOrigin,
    ) {
        self.seed(ctx.owner, kind, origin.clone());
        if kind == BKind::Panic {
            for &post in &ctx.active_post_defers {
                self.seed(post, BKind::Panic, origin.clone());
            }
        }
    }

    pub(in crate::behavior) fn link(
        &mut self,
        from: Owner,
        to: Owner,
        kind: BKind,
        origin: RuleOrigin,
    ) {
        if from == to {
            return;
        }
        self.push_rule(
            horn::Rule {
                premises: vec![BFact { owner: from, kind }],
                conclusion: BFact { owner: to, kind },
            },
            origin,
        );
    }

    pub(in crate::behavior) fn link_in_ctx(
        &mut self,
        from: Owner,
        ctx: &WalkCtx,
        kind: BKind,
        origin: RuleOrigin,
    ) {
        self.link(from, ctx.owner, kind, origin.clone());
        if kind == BKind::Panic {
            for &post in &ctx.active_post_defers {
                self.link(from, post, BKind::Panic, origin.clone());
            }
        }
    }

    pub(in crate::behavior) fn link_all_in_ctx(
        &mut self,
        from: Owner,
        ctx: &WalkCtx,
        origin: RuleOrigin,
    ) {
        self.link_in_ctx(from, ctx, BKind::Gc, origin.clone());
        if ctx.arena_depth == 0 {
            self.link_in_ctx(from, ctx, BKind::GcAlloc, origin.clone());
        }
        self.link_in_ctx(from, ctx, BKind::Alloc, origin.clone());
        self.link_in_ctx(from, ctx, BKind::Ctl, origin.clone());
        self.link_in_ctx(from, ctx, BKind::Block, origin.clone());
        self.link_in_ctx(from, ctx, BKind::Panic, origin.clone());
        self.link_in_ctx(from, ctx, BKind::Abort, origin.clone());
        self.link_in_ctx(from, ctx, BKind::Diverge, origin);
    }

    pub(in crate::behavior) fn seed_gc(
        &mut self,
        ctx: &WalkCtx,
        span: Span,
        cause: WitnessCause,
        detail: impl Into<String>,
    ) {
        let detail = detail.into();
        self.seed_in_ctx(
            ctx,
            BKind::Gc,
            RuleOrigin {
                at: Some(span),
                call: None,
                cause: Some(cause),
                detail: Some(detail.clone()),
                follow_premise: None,
            },
        );
        self.direct_gcs.push(DirectBehaviorSite {
            span,
            enclosing_fn: ctx.enclosing_fn,
            cause,
            detail: Some(detail),
            explicit: false,
        });
    }

    pub(in crate::behavior) fn seed_gc_alloc(
        &mut self,
        ctx: &WalkCtx,
        span: Span,
        cause: WitnessCause,
        detail: impl Into<String>,
    ) {
        if ctx.arena_depth > 0 {
            return;
        }
        let detail = detail.into();
        self.seed_in_ctx(
            ctx,
            BKind::GcAlloc,
            RuleOrigin {
                at: Some(span),
                call: None,
                cause: Some(cause),
                detail: Some(detail.clone()),
                follow_premise: None,
            },
        );
        self.direct_gcs.push(DirectBehaviorSite {
            span,
            enclosing_fn: ctx.enclosing_fn,
            cause,
            detail: Some(detail),
            explicit: false,
        });
    }

    pub(in crate::behavior) fn is_readonly_defunc_callable(call: &lang_ty::Callable) -> bool {
        call.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Gc)
            && !call.open_state
            && !call.state.iter().any(|c| {
                matches!(
                    c,
                    lang_ty::StateClause::Up
                        | lang_ty::StateClause::UpRef
                        | lang_ty::StateClause::UpMut
                        | lang_ty::StateClause::UpBindings(_)
                        | lang_ty::StateClause::Env
                )
            })
    }

    pub(in crate::behavior) fn is_readonly_closure_record_ty(&self, ty: &Ty, depth: usize) -> bool {
        if depth >= 8 {
            return false;
        }
        let unwrapped = self.program.unwrap_wrapper(ty.base_ty());
        let Ty::Record(fields, false) = unwrapped.base_ty() else {
            return false;
        };
        if fields.is_empty() || fields.len() > 64 {
            return false;
        }
        let mut has_callable = false;
        for member in fields.values() {
            if member.mode.variable || member.mode.mode != lang_syntax::syntax::Mode::Plain {
                return false;
            }
            if self.program.flat_sret_bytes(&member.ty).is_some() {
                continue;
            }
            match member.ty.base_ty() {
                Ty::Callable(cb) if Self::is_readonly_defunc_callable(cb) => {
                    has_callable = true;
                }
                _ if self.is_readonly_closure_record_ty(&member.ty, depth + 1) => {
                    has_callable = true;
                }
                _ => return false,
            }
        }
        has_callable
    }

    pub(in crate::behavior) fn is_readonly_closure_record_expr(
        &self,
        file: FileId,
        expr_id: ExprId,
        depth: usize,
    ) -> bool {
        if depth >= 8 {
            return false;
        }
        let ast = self.ast(file);
        let node = ast.expr(expr_id);
        let Expr::Record {
            fields,
            spread: None,
            ..
        } = &node.value
        else {
            return false;
        };
        if fields.is_empty() || fields.len() > 64 {
            return false;
        }
        let Some(ty) = self.program.types.get(&node.span) else {
            return false;
        };
        let unwrapped = self.program.unwrap_wrapper(ty.base_ty());
        let Ty::Record(rec_fields, false) = unwrapped.base_ty() else {
            return false;
        };
        let mut has_callable = false;
        for f in fields {
            let Some(member) = rec_fields.get(&f.name.value) else {
                return false;
            };
            if member.mode.variable || member.mode.mode != lang_syntax::syntax::Mode::Plain {
                return false;
            }
            let flat_ok = if let Some(v) = f.value {
                self.expr_flat_sret_bytes(file, v).is_some()
            } else {
                self.expr_fits_small_int(f.name.span)
                    || self.program.flat_sret_bytes(&member.ty).is_some()
            };
            if flat_ok {
                continue;
            }
            match member.ty.base_ty() {
                Ty::Callable(cb) if Self::is_readonly_defunc_callable(cb) => {
                    has_callable = true;
                }
                _ if f
                    .value
                    .is_some_and(|v| self.is_readonly_closure_record_expr(file, v, depth + 1)) =>
                {
                    has_callable = true;
                }
                _ => return false,
            }
        }
        has_callable
    }

    pub(in crate::behavior) fn is_non_flat_gc_composite_return(&self, ty: &Ty) -> bool {
        if self.is_readonly_closure_record_ty(ty, 0) {
            return false;
        }
        self.program.is_composite(ty) == Some(true)
            && self.program.flat_sret_bytes(ty).is_none()
            && self.program.is_flat_nogc_layout(ty) == Some(false)
    }

    pub(in crate::behavior) fn expr_fits_small_int(&self, span: Span) -> bool {
        const SMALL_INT_MIN: i128 = -(1i128 << 62);
        const SMALL_INT_MAX: i128 = (1i128 << 62) - 1;
        self.program
            .proofs
            .expr_int_bounds
            .get(&span)
            .is_some_and(|&(lo, hi)| lo <= hi && lo >= SMALL_INT_MIN && hi <= SMALL_INT_MAX)
    }

    pub(in crate::behavior) fn expr_flat_sret_bytes(
        &self,
        file: FileId,
        expr_id: ExprId,
    ) -> Option<u64> {
        let ast = self.ast(file);
        let node = ast.expr(expr_id);
        let span = node.span;
        if let Some(ty) = self.program.types.get(&span) {
            if let Some(bytes) = self.program.flat_sret_bytes(ty) {
                return Some(bytes);
            }
            if matches!(ty.erased_base(), Ty::Int) && self.expr_fits_small_int(span) {
                return Some(0);
            }
        }
        match &node.value {
            Expr::Literal(lit)
                if lit.kind == lang_syntax::syntax::LiteralKind::Int
                    && self.expr_fits_small_int(span) =>
            {
                Some(0)
            }
            Expr::Block { statements, .. } => {
                let last = *statements.last()?;
                let StmtKind::Expr(tail) = &ast.stmt(last).value.kind else {
                    return None;
                };
                self.expr_flat_sret_bytes(file, *tail)
            }
            Expr::If {
                yes, no: Some(no), ..
            } => {
                let a = self.expr_flat_sret_bytes(file, *yes)?;
                let b = self.expr_flat_sret_bytes(file, *no)?;
                Some(a.max(b))
            }
            Expr::Tuple(items) => self.seq_exprs_flat_sret_bytes(file, items),
            Expr::Record {
                fields,
                spread: None,
                ..
            } => {
                if fields.len() > 64 {
                    return None;
                }
                let mut child_sum = 0u64;
                let mut has_nested = false;
                for f in fields {
                    let val_bytes = if let Some(v) = f.value {
                        self.expr_flat_sret_bytes(file, v)?
                    } else if self.expr_fits_small_int(f.name.span) {
                        0
                    } else {
                        let def_id = self.resolve_def(f.name.span)?;
                        let bty = self.program.bindings.get(&def_id)?;
                        self.program.flat_sret_bytes(bty)?
                    };
                    if val_bytes > 0 {
                        has_nested = true;
                        child_sum = child_sum.checked_add(val_bytes)?;
                    }
                }
                let hdr = if has_nested { 32u64 } else { 24u64 };
                let total = hdr
                    .checked_add((fields.len() as u64).checked_mul(8)?)?
                    .checked_add(child_sum)?;
                (total <= lang_ty::MAX_FLAT_SRET_BYTES).then_some(total)
            }
            Expr::Wrap { args, .. } => {
                if args.len() <= 1 {
                    return args
                        .first()
                        .map_or(Some(0), |a| self.expr_flat_sret_bytes(file, a.value));
                }
                let item_ids: Vec<ExprId> = args.iter().map(|a| a.value).collect();
                self.seq_exprs_flat_sret_bytes(file, &item_ids)
            }
            Expr::Call { callee, args } => {
                let Expr::Path(path) = &ast.expr(*callee).value else {
                    return None;
                };
                let def_id = self.resolve_def(path.span)?;
                let arg_ids: Vec<ExprId> = args.iter().map(|a| a.value).collect();
                if self.program.hir.intrinsic(def_id) == Some(Intrinsic::ParJoin) {
                    self.par_join_flat_sret_bytes(file, &arg_ids)
                } else if matches!(
                    self.program.hir.definition(def_id).kind,
                    DefinitionKind::Variant(_)
                ) {
                    self.variant_args_flat_sret_bytes(file, &arg_ids)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn boxed_f64_or_bytes(&self, file: FileId, expr_id: ExprId) -> Option<u64> {
        let bytes = self.expr_flat_sret_bytes(file, expr_id)?;
        let span = self.ast(file).expr(expr_id).span;
        if self
            .program
            .types
            .get(&span)
            .is_some_and(|t| t.erased_base() == Ty::F64)
        {
            Some(24)
        } else {
            Some(bytes)
        }
    }

    fn seq_exprs_flat_sret_bytes(&self, file: FileId, items: &[ExprId]) -> Option<u64> {
        if items.is_empty() {
            return Some(0);
        }
        if items.len() > 64 {
            return None;
        }
        let mut child_sum = 0u64;
        let mut has_nested = false;
        for &item in items {
            let c = self.boxed_f64_or_bytes(file, item)?;
            if c > 0 {
                has_nested = true;
                child_sum = child_sum.checked_add(c)?;
            }
        }
        let hdr = if has_nested { 32u64 } else { 24u64 };
        let total = hdr
            .checked_add((items.len() as u64).checked_mul(8)?)?
            .checked_add(child_sum)?;
        (total <= lang_ty::MAX_FLAT_SRET_BYTES).then_some(total)
    }

    pub(in crate::behavior) fn par_join_flat_sret_bytes(
        &self,
        file: FileId,
        args: &[ExprId],
    ) -> Option<u64> {
        let [left, right] = args else {
            return None;
        };
        let ast = self.ast(file);
        let side = |branch: ExprId| match &ast.expr(branch).value {
            Expr::Closure { body, .. } => self.boxed_f64_or_bytes(file, *body),
            _ => None,
        };
        let lb = side(*left)?;
        let rb = side(*right)?;
        let child_sum = lb.checked_add(rb)?;
        let hdr = if child_sum > 0 { 32u64 } else { 24u64 };
        let total = hdr.checked_add(16)?.checked_add(child_sum)?;
        (total <= lang_ty::MAX_FLAT_SRET_BYTES).then_some(total)
    }

    pub(in crate::behavior) fn variant_args_flat_sret_bytes(
        &self,
        file: FileId,
        args: &[ExprId],
    ) -> Option<u64> {
        if args.is_empty() {
            return Some(0);
        }
        if args.len() > 64 {
            return None;
        }
        let mut child_sum = 0u64;
        let mut has_nested = false;
        for &arg in args {
            let c = self.boxed_f64_or_bytes(file, arg)?;
            if c > 0 {
                has_nested = true;
                child_sum = child_sum.checked_add(c)?;
            }
        }
        let node_sz = match args.len() {
            1 => 24u64,
            2 => 32u64,
            n => 24u64 + (n as u64) * 8,
        };
        let prefix = if has_nested { 8u64 } else { 0u64 };
        let total = prefix.checked_add(node_sz)?.checked_add(child_sum)?;
        (total <= lang_ty::MAX_FLAT_SRET_BYTES).then_some(total)
    }

    pub(in crate::behavior) fn expr_fits_machine_int(&self, span: Span) -> bool {
        self.program
            .proofs
            .expr_int_bounds
            .get(&span)
            .is_some_and(|&(lo, hi)| Self::bounds_fit_machine_int64(lo, hi))
    }

    pub(super) const fn bounds_fit_machine_int64(lo: i128, hi: i128) -> bool {
        lo <= hi
            && ((lo >= 0 && hi <= u64::MAX as i128)
                || (lo >= i64::MIN as i128 && hi <= i64::MAX as i128))
    }

    pub(in crate::behavior) fn int_literal_fits_small_int(text: &str) -> bool {
        const SMALL_INT_MIN: i128 = -(1i128 << 62);
        const SMALL_INT_MAX: i128 = (1i128 << 62) - 1;
        let clean: String = text.chars().filter(|&c| c != '_').collect();
        let parsed = if let Some(hex) = clean
            .strip_prefix("0x")
            .or_else(|| clean.strip_prefix("0X"))
        {
            i128::from_str_radix(hex, 16).ok()
        } else if let Some(bin) = clean
            .strip_prefix("0b")
            .or_else(|| clean.strip_prefix("0B"))
        {
            i128::from_str_radix(bin, 2).ok()
        } else if let Some(oct) = clean
            .strip_prefix("0o")
            .or_else(|| clean.strip_prefix("0O"))
        {
            i128::from_str_radix(oct, 8).ok()
        } else {
            clean.parse::<i128>().ok()
        };
        parsed.is_some_and(|v| (SMALL_INT_MIN..=SMALL_INT_MAX).contains(&v))
    }

    fn int_literal_fits_machine_int(text: &str) -> bool {
        let clean: String = text.chars().filter(|&c| c != '_').collect();
        let parsed = if let Some(hex) = clean
            .strip_prefix("0x")
            .or_else(|| clean.strip_prefix("0X"))
        {
            i128::from_str_radix(hex, 16).ok()
        } else if let Some(bin) = clean
            .strip_prefix("0b")
            .or_else(|| clean.strip_prefix("0B"))
        {
            i128::from_str_radix(bin, 2).ok()
        } else if let Some(oct) = clean
            .strip_prefix("0o")
            .or_else(|| clean.strip_prefix("0O"))
        {
            i128::from_str_radix(oct, 8).ok()
        } else {
            clean.parse::<i128>().ok()
        };
        parsed.is_some_and(|v| Self::bounds_fit_machine_int64(v, v))
    }

    pub(in crate::behavior) fn record_package_no_checks(
        &mut self,
        no: lang_source::target::NoProfile,
    ) {
        let mut main_fns = Vec::new();
        let mut pub_fns = Vec::new();
        for file in self.program.hir.files() {
            if self.program.hir.is_embedded_stdlib_file(file.id) {
                continue;
            }
            self.collect_package_entry_fns(file.id, &file.ast.items, &mut main_fns, &mut pub_fns);
        }
        let mut behaviors = Vec::new();
        if no.alloc {
            behaviors.push((
                lang_syntax::syntax::ForbiddenBehavior::Alloc,
                "may dynamically allocate memory",
            ));
        } else if no.gc {
            behaviors.push((
                lang_syntax::syntax::ForbiddenBehavior::Gc,
                "may allocate on the GC heap",
            ));
        }
        if no.ctl {
            behaviors.push((
                lang_syntax::syntax::ForbiddenBehavior::Ctl,
                "may suspend via unhandled ctl",
            ));
        }
        if no.block {
            behaviors.push((
                lang_syntax::syntax::ForbiddenBehavior::Block,
                "may block the OS thread",
            ));
        }
        if no.panic {
            behaviors.push((lang_syntax::syntax::ForbiddenBehavior::Panic, "may panic"));
        }
        if no.abort {
            behaviors.push((lang_syntax::syntax::ForbiddenBehavior::Abort, "may abort"));
        }
        if no.diverge {
            behaviors.push((
                lang_syntax::syntax::ForbiddenBehavior::Diverge,
                "may diverge",
            ));
        }
        if !main_fns.is_empty() {
            for (def_id, span) in main_fns {
                for &(behavior, phrase) in &behaviors {
                    let atom = behavior.as_str();
                    self.forbid_checks.push(super::ForbidCheck {
                        span,
                        behavior,
                        target: super::ForbidTarget::Owner(Owner::Fn(def_id)),
                        message: format!(
                            "entrypoint `main` {phrase} in a `no = [\"{atom}\"]` package"
                        ),
                        is_coercion: false,
                    });
                }
            }
        } else {
            for (def_id, span, name) in pub_fns {
                for &(behavior, phrase) in &behaviors {
                    let atom = behavior.as_str();
                    self.forbid_checks.push(super::ForbidCheck {
                        span,
                        behavior,
                        target: super::ForbidTarget::Owner(Owner::Fn(def_id)),
                        message: format!(
                            "public function `{name}` {phrase} in a `no = [\"{atom}\"]` library package"
                        ),
                        is_coercion: false,
                    });
                }
            }
        }
    }

    pub(in crate::behavior) fn record_interrupt_no_checks(&mut self) {
        use lang_syntax::syntax::ForbiddenBehavior as FB;
        let checks = [
            (FB::Gc, "may allocate on the GC heap"),
            (FB::Alloc, "may dynamically allocate memory"),
            (FB::Ctl, "may suspend via unhandled ctl"),
            (FB::Block, "may block the OS thread"),
            (FB::Panic, "may panic"),
            (FB::Abort, "may abort"),
            (FB::Diverge, "may diverge"),
        ];
        for (&def_id, sym) in &self.program.interrupt_fns {
            if self.analysis.tainted_defs.contains(&def_id) {
                continue;
            }
            let span = self.program.hir.definition(def_id).name.span;
            for (behavior, phrase) in checks {
                self.forbid_checks.push(super::ForbidCheck {
                    span,
                    behavior,
                    target: super::ForbidTarget::Owner(Owner::Fn(def_id)),
                    message: format!(
                        "interrupt handler `{sym}` {phrase} (interrupt handlers require `@no(Effect::Unbounded)`)"
                    ),
                    is_coercion: false,
                });
            }
        }
    }

    fn collect_package_entry_fns(
        &mut self,
        file: FileId,
        items: &[StmtId],
        main_fns: &mut Vec<(DefinitionId, Span)>,
        pub_fns: &mut Vec<(DefinitionId, Span, String)>,
    ) {
        for &stmt_id in items {
            let stmt = self.ast(file).stmt(stmt_id);
            match &stmt.value.kind {
                StmtKind::Function(function) if !function.is_meta => {
                    if let Some(def_id) = self.resolve_def(function.name.span) {
                        if self.analysis.tainted_defs.contains(&def_id) {
                            continue;
                        }
                        if function.name.value == "main" {
                            main_fns.push((def_id, function.name.span));
                        } else if stmt.value.visibility == lang_syntax::syntax::Visibility::Public {
                            pub_fns.push((
                                def_id,
                                function.name.span,
                                display_def_name(&self.program.hir, def_id),
                            ));
                        }
                    }
                }
                StmtKind::Sub { items, .. } => {
                    self.collect_package_entry_fns(file, items, main_fns, pub_fns);
                }
                _ => {}
            }
        }
    }

    pub(in crate::behavior) fn walk_items(
        &mut self,
        file: FileId,
        items: &[StmtId],
        user_file: bool,
        reachable_stdlib: Option<&std::collections::HashSet<DefinitionId>>,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        for &stmt_id in items {
            let stmt = self.ast(file).stmt(stmt_id);
            match &stmt.value.kind {
                StmtKind::Function(function) => {
                    if let Some(def_id) = self.resolve_def(function.name.span) {
                        if self.analysis.tainted_defs.contains(&def_id) {
                            continue;
                        }
                        if function.body.is_some()
                            && reachable_stdlib.is_some_and(|set| !set.contains(&def_id))
                        {
                            continue;
                        }
                        all_fns.push(def_id);
                        self.walk_function(file, def_id, function, user_file, all_fns);
                    }
                }
                StmtKind::Sub { items, .. } | StmtKind::ForeignUse { items, .. } => {
                    self.walk_items(file, items, user_file, reachable_stdlib, all_fns);
                }
                _ => {}
            }
        }
    }

    fn walk_function(
        &mut self,
        file: FileId,
        def_id: DefinitionId,
        function: &lang_syntax::syntax::Function,
        user_file: bool,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        // Compile-time `meta fn` runs under `E0811` static step budget and never executes at runtime.
        if function.is_meta {
            return;
        }

        let owner = Owner::Fn(def_id);

        // Record explicit `@no(...)` behavior contracts on this function (including aliases, `all`,
        // and inherited `sub Name @no(...)` contracts).
        if function.body.is_some()
            && let Some(call) = self.program.callables.get(&def_id)
        {
            if let Ty::Callable(ret_call) = &call.result
                && (ret_call.open_state
                    || ret_call
                        .state
                        .iter()
                        .any(lang_ty::StateClause::has_writable_up))
            {
                self.seed(
                    owner,
                    BKind::Gc,
                    RuleOrigin {
                        at: Some(function.name.span),
                        call: None,
                        cause: Some(WitnessCause::DynamicClosure),
                        detail: Some(
                            "returning an escaping mutable closure (`&up`) allocates a heap-shared mutable cell; use a `sub`-sealed flat `mut` nominal type in `@no(gc)`".into(),
                        ),
                        follow_premise: None,
                    },
                );
            }
            let forbids = call.effective_forbid_behaviors();
            if !forbids.is_empty() {
                let fn_name = display_def_name(&self.program.hir, def_id);
                let default_span = function
                    .signature
                    .obligations
                    .forbids
                    .first()
                    .map_or(function.name.span, |p| p.span);
                for behavior in forbids {
                    let span = function
                        .signature
                        .obligations
                        .forbids
                        .iter()
                        .find(|p| {
                            p.segments.first().is_some_and(|s| {
                                p.segments.len() == 1 && s.name.value == behavior.as_str()
                            })
                        })
                        .map_or(default_span, |p| p.span);
                    self.forbid_checks.push(super::ForbidCheck {
                        span,
                        behavior,
                        target: super::ForbidTarget::Owner(owner),
                        message: format!(
                            "function `{fn_name}` declares `@no({})` but may trigger `@{}`",
                            behavior.as_str(),
                            behavior.as_str()
                        ),
                        is_coercion: false,
                    });
                }
            }
        }

        // Walk `where` helpers attached to the function first so helper functions are registered.
        self.walk_items(file, &function.helpers, user_file, None, all_fns);

        // Bodyless stdlib primitives & `decl` FFI functions: seed exact runtime failure/termination traits.
        if function.body.is_none() {
            if self.program.hir.is_decl_fn(def_id) {
                let name = display_def_name(&self.program.hir, def_id);
                let call = self.program.callables.get(&def_id);
                let returns_ffi_error_or_fault = call.is_some_and(|call| {
                    let mut res = &call.result;
                    while let lang_ty::Ty::Refined(base, _) = res {
                        res = base;
                    }
                    if let lang_ty::Ty::Adt(adt) = res
                        && self.program.hir.std_type(adt.definition)
                            == Some(lang_hir::StdType::Result)
                        && let Some(lang_ty::GenericValue::Type(err_ty)) = adt.arguments.get(1)
                    {
                        let mut err = err_ty;
                        while let lang_ty::Ty::Refined(base, _) = err {
                            err = base;
                        }
                        matches!(
                            err,
                            lang_ty::Ty::Adt(err_adt)
                                if self.program.hir.is_ffi_error(err_adt.definition)
                                    || self.program.hir.is_ffi_fault(err_adt.definition)
                        )
                    } else {
                        false
                    }
                });
                let vouched_no_abort = call.is_some_and(|c| {
                    c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Abort)
                });
                let vouched_no_diverge = call.is_some_and(|c| {
                    c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Diverge)
                });
                let vouched_no_panic = call.is_some_and(|c| {
                    c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Panic)
                });
                let vouched_no_alloc = call.is_some_and(|c| {
                    c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Alloc)
                });
                let vouched_no_blocking = call.is_some_and(|c| {
                    c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Block)
                });
                let has_io =
                    call.is_some_and(|c| c.open_effects || c.effect_heads().any(|h| h == "io"));
                let mk_origin = || RuleOrigin {
                    at: None,
                    call: Some(name.clone()),
                    cause: Some(WitnessCause::Ffi),
                    detail: None,
                    follow_premise: None,
                };
                if !vouched_no_abort {
                    self.seed(owner, BKind::Abort, mk_origin());
                }
                if !vouched_no_diverge {
                    self.seed(owner, BKind::Diverge, mk_origin());
                }
                if !returns_ffi_error_or_fault && !vouched_no_panic {
                    self.seed(owner, BKind::Panic, mk_origin());
                }
                if !vouched_no_alloc {
                    self.seed(owner, BKind::Alloc, mk_origin());
                }
                if has_io && !vouched_no_blocking {
                    self.seed(
                        owner,
                        BKind::Block,
                        RuleOrigin {
                            at: None,
                            call: Some(name.clone()),
                            cause: Some(WitnessCause::BlockingCall),
                            detail: None,
                            follow_premise: None,
                        },
                    );
                }
                // Foreign FFI marshals GC heap objects if any param/return is non-flat.
                // Note: `x |> U32` / `-> |> U32` store their range proof in `param_int_bounds` /
                // `exported_return_proofs` while keeping `Ty::Int` as the base type.
                let param_defs: Vec<Option<DefinitionId>> = function
                    .signature
                    .params
                    .iter()
                    .filter(|p| !p.is_meta)
                    .map(|p| {
                        p.name
                            .as_ref()
                            .and_then(|n| self.program.hir.resolve(n.span))
                            .and_then(Resolution::definition)
                    })
                    .collect();
                let return_bounded_small_int = self
                    .program
                    .proofs
                    .exported_return_proofs
                    .get(&def_id)
                    .is_some_and(|proofs| {
                        use lang_ty::solver::{ProofAtom, ProofPred};
                        let is_subj = |a: &ProofAtom| {
                            matches!(a, ProofAtom::Val(p) if p.param_idx == 0 && p.path.is_empty() && !p.is_entry)
                        };
                        let mut lo = i128::MIN;
                        let mut hi = i128::MAX;
                        fn walk_pred(
                            pred: &ProofPred<ProofAtom>,
                            is_subj: &dyn Fn(&ProofAtom) -> bool,
                            lo: &mut i128,
                            hi: &mut i128,
                        ) {
                            match pred {
                                ProofPred::And(items) => {
                                    for p in items {
                                        walk_pred(p, is_subj, lo, hi);
                                    }
                                }
                                ProofPred::DiffLe { lhs, rhs, bound } => {
                                    if lhs.is_none() && rhs.as_ref().is_some_and(is_subj) {
                                        *lo = (*lo).max(-*bound);
                                    } else if lhs.as_ref().is_some_and(is_subj) && rhs.is_none() {
                                        *hi = (*hi).min(*bound);
                                    }
                                }
                                _ => {}
                            }
                        }
                        for ep in proofs {
                            if !ep.is_payload
                                && let Some(pred) = &ep.pred
                            {
                                walk_pred(pred, &is_subj, &mut lo, &mut hi);
                            }
                        }
                        Self::bounds_fit_machine_int64(lo, hi)
                    });
                let needs_gc_marshal = call.is_some_and(|call| {
                    let params_non_flat = call.parameters.iter().enumerate().any(|(idx, p)| {
                        if self.program.is_flat_nogc_layout(&p.ty) == Some(true) {
                            return false;
                        }
                        if matches!(p.ty.base_ty(), Ty::Int)
                            && let Some(Some(pid)) = param_defs.get(idx)
                            && let Some(&(lo, hi)) = self.program.proofs.param_int_bounds.get(pid)
                            && Self::bounds_fit_machine_int64(lo, hi)
                        {
                            return false;
                        }
                        true
                    });
                    let ret_non_flat =
                        if self.program.is_flat_nogc_layout(&call.result) == Some(true) {
                            false
                        } else {
                            !(matches!(call.result.base_ty(), Ty::Int) && return_bounded_small_int)
                        };
                    params_non_flat || ret_non_flat
                });
                let returns_composite =
                    call.is_some_and(|call| self.program.is_composite(&call.result) == Some(true));
                if needs_gc_marshal {
                    self.seed(owner, BKind::Gc, mk_origin());
                } else if returns_composite {
                    self.seed(owner, BKind::GcAlloc, mk_origin());
                }
                return;
            }
            if let Some(intrinsic) = self.program.hir.intrinsic(def_id)
                && let Some(spec) = lang_hir::primitive_spec_by_intrinsic(intrinsic)
            {
                let name = display_def_name(&self.program.hir, def_id);
                let flags = spec.behaviors;
                if flags.contains(lang_hir::BehaviorFlags::MAY_GC) {
                    self.seed(
                        owner,
                        BKind::Gc,
                        RuleOrigin {
                            at: None,
                            call: Some(name.clone()),
                            cause: Some(WitnessCause::GcBuiltin),
                            detail: None,
                            follow_premise: None,
                        },
                    );
                }
                if flags.contains(lang_hir::BehaviorFlags::MAY_OS_ALLOC) {
                    self.seed(
                        owner,
                        BKind::Alloc,
                        RuleOrigin {
                            at: None,
                            call: Some(name.clone()),
                            cause: Some(WitnessCause::OsAlloc),
                            detail: None,
                            follow_premise: None,
                        },
                    );
                }
                if flags.contains(lang_hir::BehaviorFlags::MAY_BLOCK) {
                    self.seed(
                        owner,
                        BKind::Block,
                        RuleOrigin {
                            at: None,
                            call: Some(name.clone()),
                            cause: Some(WitnessCause::BlockingCall),
                            detail: None,
                            follow_premise: None,
                        },
                    );
                }
                if flags.contains(lang_hir::BehaviorFlags::MAY_PANIC) {
                    self.seed(
                        owner,
                        BKind::Panic,
                        RuleOrigin {
                            at: None,
                            call: Some(name.clone()),
                            cause: Some(WitnessCause::Panic),
                            detail: None,
                            follow_premise: None,
                        },
                    );
                }
                if flags.contains(lang_hir::BehaviorFlags::MAY_DIVERGE) {
                    self.seed(
                        owner,
                        BKind::Diverge,
                        RuleOrigin {
                            at: None,
                            call: Some(name),
                            cause: Some(WitnessCause::Ffi),
                            detail: None,
                            follow_premise: None,
                        },
                    );
                }
            }
            return;
        }

        let mut formal_indices = BTreeMap::new();
        for (idx, param) in function.signature.params.iter().enumerate() {
            if let Some(name) = &param.name
                && let Some(param_id) = self.resolve_def(name.span)
            {
                formal_indices.insert(param_id, idx);
            }
        }

        let parametric_formals: BTreeSet<DefinitionId> = formal_indices.keys().copied().collect();

        let mut ctx = WalkCtx {
            owner,
            enclosing_fn: Some(def_id),
            file,
            in_defer: false,
            arena_depth: 0,
            region_tokens: BTreeMap::new(),
            formal_indices,
            parametric_formals,
            local_closures: BTreeMap::new(),
            local_record_fields: BTreeMap::new(),
            non_zero_locals: BTreeSet::new(),
            active_post_defers: Vec::new(),
            handlers: Vec::new(),
            may_produce_stack_composite: false,
            user_file,
        };

        if let Some(body) = function.body {
            self.latent.parameters(owner, &ctx.formal_indices);
            self.latent.result(owner, file, body);
            if function.is_with {
                let body_node = self.ast(file).expr(body);
                let body_span = body_node.span;
                let mut installed = Vec::new();
                if let Expr::Block {
                    statements,
                    helpers,
                } = &body_node.value
                {
                    let statements = statements.clone();
                    let helpers = helpers.clone();
                    self.walk_block_impl(
                        &mut ctx,
                        &statements,
                        &helpers,
                        body_span,
                        all_fns,
                        Some(&mut installed),
                    );
                } else {
                    self.walk_expr(&mut ctx, body, all_fns);
                }
                if let Some(call) = self.program.callables.get(&def_id).cloned() {
                    let mut recorded_ops = Vec::new();
                    for eff in &call.with_effects {
                        if let Some(eff_def) = self.program.effect_definition(eff) {
                            let eff_short = self.program.hir.definition(eff_def).name.value.clone();
                            for op_id in self.program.hir.effect_operations(eff_def) {
                                let op_short = &self.program.hir.definition(op_id).name.value;
                                let op_export = self.program.hir.export_name(op_id);
                                recorded_ops.push((op_export, op_id));
                                let suffix = format!("::{op_short}");
                                if let Some((hkey, hspan, Some(src_owner))) =
                                    installed.iter().rev().find(|(k, _, _)| {
                                        k.effect_head() == eff_short && k.op.ends_with(&suffix)
                                    })
                                {
                                    let dst_owner = Owner::WithOp(def_id, op_id);
                                    let origin = RuleOrigin {
                                        at: Some(*hspan),
                                        call: Some(hkey.label()),
                                        cause: None,
                                        detail: None,
                                        follow_premise: Some(0),
                                    };
                                    for kind in [
                                        BKind::Gc,
                                        BKind::GcAlloc,
                                        BKind::Alloc,
                                        BKind::Ctl,
                                        BKind::Block,
                                        BKind::Panic,
                                        BKind::Abort,
                                        BKind::Diverge,
                                    ] {
                                        self.link(*src_owner, dst_owner, kind, origin.clone());
                                    }
                                }
                            }
                        }
                    }
                    if !recorded_ops.is_empty() {
                        self.with_fn_ops.insert(def_id, recorded_ops);
                    }
                    let ret_ty = call.result.clone();
                    if ctx.may_produce_stack_composite
                        && matches!(
                            call.result_mode,
                            lang_syntax::syntax::Mode::Plain | lang_syntax::syntax::Mode::New
                        )
                        && self.is_non_flat_gc_composite_return(&ret_ty)
                    {
                        self.seed(
                            owner,
                            BKind::Gc,
                            RuleOrigin {
                                at: Some(function.name.span),
                                call: None,
                                cause: Some(WitnessCause::GcAlloc),
                                detail: Some(
                                    "returning non-flat composite type requires GC heap (cannot use stack sret; refine int fields e.g. I32/U32)".into(),
                                ),
                                follow_premise: None,
                            },
                        );
                    }
                    self.check_callable_coercion(&ctx, body, &ret_ty, "function return type");
                }
            } else {
                self.walk_expr(&mut ctx, body, all_fns);
                if let Some(call) = self.program.callables.get(&def_id) {
                    let ret_ty = call.result.clone();
                    if ctx.may_produce_stack_composite
                        && matches!(
                            call.result_mode,
                            lang_syntax::syntax::Mode::Plain | lang_syntax::syntax::Mode::New
                        )
                        && self.is_non_flat_gc_composite_return(&ret_ty)
                    {
                        self.seed(
                            owner,
                            BKind::Gc,
                            RuleOrigin {
                                at: Some(function.name.span),
                                call: None,
                                cause: Some(WitnessCause::GcAlloc),
                                detail: Some(
                                    "returning non-flat composite type requires GC heap (cannot use stack sret; refine int fields e.g. I32/U32)".into(),
                                ),
                                follow_premise: None,
                            },
                        );
                    }
                    self.check_callable_coercion(&ctx, body, &ret_ty, "function return type");
                }
            }
        }
    }

    pub(in crate::behavior) fn check_callable_coercion(
        &mut self,
        ctx: &WalkCtx,
        expr_id: ExprId,
        expected_ty: &Ty,
        context: &str,
    ) {
        let Ty::Callable(expected_cb) = expected_ty else {
            return;
        };
        let forbids = expected_cb.effective_forbid_behaviors();
        if forbids.is_empty() {
            return;
        }
        // Peel blocks and control-flow joins so returning `{ \x -> ... }` or
        // `if flag { \x -> ... } else { \x -> ... }` checks every leaf closure!
        let expr_val = self.ast(ctx.file).expr(expr_id).value.clone();
        match expr_val {
            Expr::Block { statements, .. } => {
                if let Some(&last) = statements.last()
                    && let StmtKind::Expr(inner) = self.ast(ctx.file).stmt(last).value.kind
                {
                    self.check_callable_coercion(ctx, inner, expected_ty, context);
                    return;
                }
            }
            Expr::If { yes, no, .. } => {
                self.check_callable_coercion(ctx, yes, expected_ty, context);
                if let Some(eb) = no {
                    self.check_callable_coercion(ctx, eb, expected_ty, context);
                }
                return;
            }
            Expr::Match { arms, .. } => {
                for arm in &arms {
                    arm.for_each_case(&mut |_, _, body| {
                        self.check_callable_coercion(ctx, body, expected_ty, context);
                    });
                }
                return;
            }
            Expr::GuardMatch { arms, .. } => {
                for arm in &arms {
                    let body = match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(b)
                        | lang_syntax::syntax::GuardArm::Cond { body: b, .. } => *b,
                    };
                    self.check_callable_coercion(ctx, body, expected_ty, context);
                }
                return;
            }
            _ => {}
        }
        let expr_span = self.ast(ctx.file).expr(expr_id).span;
        let cb_owner = self.callable_owner(ctx, expr_id);
        let actual_ty = self.program.types.get(&expr_span);
        self.check_callable_value(
            expr_span,
            Some(expr_id),
            actual_ty,
            expected_cb,
            cb_owner,
            context,
        );
    }

    fn check_callable_value(
        &mut self,
        expr_span: Span,
        expr_id: Option<ExprId>,
        actual_ty: Option<&Ty>,
        expected_cb: &lang_ty::Callable,
        cb_owner: Option<Owner>,
        context: &str,
    ) {
        for behavior in expected_cb.effective_forbid_behaviors() {
            if behavior == lang_syntax::syntax::ForbiddenBehavior::Ctl {
                continue;
            }
            let target = if let Some(owner) = cb_owner {
                super::ForbidTarget::Owner(owner)
            } else if matches!(actual_ty, Some(Ty::Callable(c)) if c.forbids_behavior(behavior)) {
                continue;
            } else if behavior == lang_syntax::syntax::ForbiddenBehavior::Panic
                && let Some(expr) = expr_id
            {
                super::ForbidTarget::Value(expr_span.file, expr)
            } else {
                super::ForbidTarget::OpaqueMissing
            };
            self.forbid_checks.push(super::ForbidCheck {
                span: expr_span,
                behavior,
                target,
                message: format!(
                    "callable does not satisfy `@no({})` required by {context}",
                    behavior.as_str()
                ),
                is_coercion: true,
            });
        }
    }

    fn check_nested_contract(
        &mut self,
        span: Span,
        expr: Option<ExprId>,
        actual: &Ty,
        expected: &Ty,
    ) {
        for behavior in actual.missing_nested_behaviors(expected) {
            // A concrete continuation can justify its own invocation promise.
            // It cannot justify a stronger type for some value it later returns.
            let target = if behavior == lang_syntax::syntax::ForbiddenBehavior::Panic
                && let Some(expr) = expr
                && let Some(from) = self.program.extract_ctl_callable(actual)
                && let Some(to) = self.program.extract_ctl_callable(expected)
                && to.forbids_behavior(behavior)
                && !from.forbids_behavior(behavior)
                && from.result == to.result
                && from.parameters == to.parameters
            {
                super::ForbidTarget::Value(span.file, expr)
            } else {
                super::ForbidTarget::OpaqueMissing
            };
            self.forbid_checks.push(super::ForbidCheck {
                span,
                behavior,
                target,
                message: format!(
                    "stored callable does not establish `@no({})` required by the destination type",
                    behavior.as_str()
                ),
                is_coercion: true,
            });
        }
    }

    fn check_field_shorthand(&mut self, ctx: &WalkCtx, span: Span) {
        let Some(expected) = self.program.callable_expectations.get(&span) else {
            return;
        };
        let Some(def) = self.resolve_def(span) else {
            return;
        };
        let actual = self.program.bindings.get(&def);
        if let Ty::Callable(cb) = expected.base_ty() {
            let owner = ctx
                .local_closures
                .get(&def)
                .copied()
                .map(Owner::Closure)
                .or_else(|| {
                    self.program
                        .callables
                        .contains_key(&def)
                        .then_some(Owner::Fn(def))
                });
            self.check_callable_value(span, None, actual, cb, owner, "record field");
        }
        if let Some(actual) = actual {
            self.check_nested_contract(span, None, actual, expected);
        }
    }
}

pub(in crate::behavior) fn display_def_name(hir: &Program, id: DefinitionId) -> String {
    let def = hir.definition(id);
    if hir.is_stdlib_file(def.name.span.file) {
        let export = hir.export_name(id);
        if let Some(rest) = export.strip_prefix("std/") {
            return format!("std/{rest}");
        }
        export
    } else {
        def.name.value.clone()
    }
}
