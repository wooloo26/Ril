use std::collections::{BTreeMap, BTreeSet};

use lang_hir::{DefinitionId, DefinitionKind, Intrinsic, Program, Resolution};
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{
    Ast, Condition, Expr, ExprId, Handler, Mode, Pattern, StmtId, StmtKind, StringPart,
};
use lang_ty::Ty;

use super::{
    BFact, BKind, ClosureMeta, Collector, DirectBehaviorSite, FactoryFieldTarget, HandlerKey,
    KnownFieldTarget, Owner, RuleOrigin, WalkCtx, WithSiteFact, WitnessCause,
};
use crate::horn;

impl<'a> Collector<'a> {
    pub(super) fn ast(&self, file: FileId) -> &'a Ast {
        &self.program.hir.file(file).ast
    }

    pub(super) fn resolve_def(&self, span: Span) -> Option<DefinitionId> {
        self.program
            .hir
            .resolve(span)
            .and_then(Resolution::definition)
    }

    pub(super) fn push_rule(&mut self, rule: horn::Rule<BFact>, origin: RuleOrigin) {
        self.rules.push(rule);
        self.origins.push(origin);
    }

    pub(super) fn seed(&mut self, owner: Owner, kind: BKind, origin: RuleOrigin) {
        self.push_rule(
            horn::Rule {
                premises: Vec::new(),
                conclusion: BFact { owner, kind },
            },
            origin,
        );
    }

    pub(super) fn seed_in_ctx(&mut self, ctx: &WalkCtx, kind: BKind, origin: RuleOrigin) {
        self.seed(ctx.owner, kind, origin.clone());
        if kind == BKind::Panic {
            for &post in &ctx.active_post_defers {
                self.seed(post, BKind::Panic, origin.clone());
            }
        }
    }

    pub(super) fn link(&mut self, from: Owner, to: Owner, kind: BKind, origin: RuleOrigin) {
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

    pub(super) fn link_in_ctx(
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

    pub(super) fn link_all_in_ctx(&mut self, from: Owner, ctx: &WalkCtx, origin: RuleOrigin) {
        self.link_in_ctx(from, ctx, BKind::Gc, origin.clone());
        if ctx.arena_depth == 0 {
            self.link_in_ctx(from, ctx, BKind::GcAlloc, origin.clone());
        }
        self.link_in_ctx(from, ctx, BKind::Alloc, origin.clone());
        self.link_in_ctx(from, ctx, BKind::Ctl, origin.clone());
        self.link_in_ctx(from, ctx, BKind::Blocking, origin.clone());
        self.link_in_ctx(from, ctx, BKind::Panic, origin.clone());
        self.link_in_ctx(from, ctx, BKind::Abort, origin.clone());
        self.link_in_ctx(from, ctx, BKind::Diverge, origin);
    }

    pub(super) fn seed_gc(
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

    pub(super) fn seed_gc_alloc(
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

    pub(super) fn expr_fits_small_int(&self, span: Span) -> bool {
        const SMALL_INT_MIN: i128 = -(1i128 << 62);
        const SMALL_INT_MAX: i128 = (1i128 << 62) - 1;
        self.program
            .proofs
            .expr_int_bounds
            .get(&span)
            .is_some_and(|&(lo, hi)| lo <= hi && lo >= SMALL_INT_MIN && hi <= SMALL_INT_MAX)
    }

    pub(super) fn expr_flat_sret_bytes(&self, file: FileId, expr_id: ExprId) -> Option<u64> {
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

    pub(super) fn par_join_flat_sret_bytes(&self, file: FileId, args: &[ExprId]) -> Option<u64> {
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

    pub(super) fn variant_args_flat_sret_bytes(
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

    pub(super) fn expr_fits_machine_int(&self, span: Span) -> bool {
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

    pub(super) fn record_package_no_checks(&mut self, no: lang_source::target::NoProfile) {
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
        if no.blocking {
            behaviors.push((
                lang_syntax::syntax::ForbiddenBehavior::Blocking,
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

    pub(super) fn walk_items(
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
                        if function.body.is_some()
                            && reachable_stdlib.is_some_and(|set| !set.contains(&def_id))
                        {
                            continue;
                        }
                        all_fns.push(def_id);
                        self.walk_function(file, def_id, function, user_file, all_fns);
                    }
                }
                StmtKind::Sub { items, .. } | StmtKind::Decl { items, .. } => {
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
                        .any(|s| matches!(s, lang_ty::StateClause::Share) || s.has_writable_up()))
            {
                self.seed(
                    owner,
                    BKind::Gc,
                    RuleOrigin {
                        at: Some(function.name.span),
                        call: None,
                        cause: Some(WitnessCause::DynamicClosure),
                        detail: Some(
                            "returning an escaping mutable closure (`&up`/`&^mut`) allocates a heap-shared mutable cell; use a `sub`-sealed flat `mut` nominal type in `@no(gc)`".into(),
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
                    c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Blocking)
                });
                let has_io = call.is_some_and(|c| {
                    c.open_effects || c.direct_open_effects || c.effect_heads().any(|h| h == "io")
                });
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
                        BKind::Blocking,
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
                        use lang_ty::dbm::{ProofAtom, ProofPred};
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
                let returns_shared_obj = call
                    .is_some_and(|call| self.program.is_shared_object(&call.result) == Some(true));
                if needs_gc_marshal {
                    self.seed(owner, BKind::Gc, mk_origin());
                } else if returns_shared_obj {
                    self.seed(owner, BKind::GcAlloc, mk_origin());
                }
                return;
            }
            if let Some(intrinsic) = self.program.hir.intrinsic(def_id) {
                let name = display_def_name(&self.program.hir, def_id);
                if Self::intrinsic_may_gc(intrinsic) {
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
                if Self::intrinsic_may_os_alloc(intrinsic) {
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
                if Self::intrinsic_may_blocking(intrinsic) {
                    self.seed(
                        owner,
                        BKind::Blocking,
                        RuleOrigin {
                            at: None,
                            call: Some(name.clone()),
                            cause: Some(WitnessCause::BlockingCall),
                            detail: None,
                            follow_premise: None,
                        },
                    );
                }
                match intrinsic {
                    Intrinsic::Panic => {
                        self.seed(
                            owner,
                            BKind::Panic,
                            RuleOrigin {
                                at: None,
                                call: Some(name),
                                cause: Some(WitnessCause::Panic),
                                detail: None,
                                follow_premise: None,
                            },
                        );
                    }
                    Intrinsic::ReadStdinBytes
                    | Intrinsic::ReadStdinLine
                    | Intrinsic::ReadStdinExact
                    | Intrinsic::ProcRun
                    | Intrinsic::ProcExit
                    | Intrinsic::ProcWait
                    | Intrinsic::TimeSleepMs => {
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
                    _ => {}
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
            user_file,
        };

        if let Some(body) = function.body {
            self.walk_expr(&mut ctx, body, all_fns);
            if let Some(call) = self.program.callables.get(&def_id) {
                let ret_ty = call.result.clone();
                self.check_callable_coercion(&ctx, body, &ret_ty, "function return type");
            }
        }
    }

    pub(super) fn check_callable_coercion(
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
                    self.check_callable_coercion(ctx, arm.body, expected_ty, context);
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
        for behavior in forbids {
            if behavior == lang_syntax::syntax::ForbiddenBehavior::Ctl {
                continue;
            }
            let target = if let Some(owner) = cb_owner {
                super::ForbidTarget::Owner(owner)
            } else if matches!(actual_ty, Some(Ty::Callable(c)) if c.forbids_behavior(behavior)) {
                continue;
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

    fn walk_block(
        &mut self,
        ctx: &mut WalkCtx,
        statements: &[StmtId],
        helpers: &[StmtId],
        block_span: Span,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        self.walk_items(ctx.file, helpers, ctx.user_file, None, all_fns);
        let saved_post_defers = ctx.active_post_defers.len();
        let saved_handlers = ctx.handlers.len();
        let saved_closures = ctx.local_closures.clone();
        let saved_record_fields = ctx.local_record_fields.clone();
        let saved_non_zero = ctx.non_zero_locals.clone();

        for &stmt_id in statements {
            let stmt = self.ast(ctx.file).stmt(stmt_id);
            let stmt_span = stmt.span;
            match &stmt.value.kind {
                StmtKind::Function(function) => {
                    if let Some(def_id) = self.resolve_def(function.name.span) {
                        all_fns.push(def_id);
                        self.walk_function(ctx.file, def_id, function, ctx.user_file, all_fns);
                    }
                }
                StmtKind::Sub { items, .. } | StmtKind::Decl { items, .. } => {
                    self.walk_items(ctx.file, items, ctx.user_file, None, all_fns);
                }
                StmtKind::Binding(binding) => {
                    let pattern = &binding.pattern;
                    let value = &binding.value;
                    let fallback = &binding.fallback;
                    if let Some(expr) = value {
                        self.walk_expr(ctx, *expr, all_fns);
                        if let Some(ty_id) = binding.ty {
                            let ty_span = self.ast(ctx.file).ty(ty_id).span;
                            if let Some(expected_ty) = self.program.types.get(&ty_span).cloned() {
                                self.check_callable_coercion(
                                    ctx,
                                    *expr,
                                    &expected_ty,
                                    "binding type annotation",
                                );
                            }
                        }
                        if let Pattern::Binding(pat_storage, name) =
                            &self.ast(ctx.file).pattern(*pattern).value
                            && let Some(binding_id) = self.resolve_def(name.span)
                        {
                            if matches!(
                                &self.ast(ctx.file).expr(*expr).value,
                                Expr::Closure { .. } | Expr::Accessor(_)
                            ) {
                                ctx.local_closures
                                    .insert(binding_id, self.ast(ctx.file).expr(*expr).span);
                            }
                            if let Expr::Call { callee, .. } = &self.ast(ctx.file).expr(*expr).value
                                && let Expr::Path(p) = &self.ast(ctx.file).expr(*callee).value
                                && let Some(cid) = self.resolve_def(p.span)
                                && self.program.hir.intrinsic(cid)
                                    == Some(Intrinsic::SysArenaCurrent)
                            {
                                ctx.region_tokens.insert(binding_id, ctx.arena_depth);
                            }
                            let immutable_slot = !binding.storage.variable
                                && binding.storage.slot_path.is_none()
                                && binding.storage.slot_expr.is_none()
                                && binding.storage.mode_path.is_none()
                                && !pat_storage.variable
                                && pat_storage.slot_path.is_none()
                                && pat_storage.slot_expr.is_none()
                                && pat_storage.mode_path.is_none();
                            if immutable_slot
                                && let Some(fields) = self.resolve_record_expr_fields(ctx, *expr)
                            {
                                ctx.local_record_fields.insert(binding_id, fields);
                            }
                        }
                    }
                    if let Some(fb) = fallback {
                        self.walk_expr(ctx, *fb, all_fns);
                    }
                }
                StmtKind::Defer(body) => {
                    let defer_owner = Owner::Defer(stmt_span);
                    let post_owner = Owner::PostDefer(stmt_span);

                    // Walk defer body under its own child owner with `in_defer = true`.
                    let mut defer_ctx = WalkCtx {
                        owner: defer_owner,
                        enclosing_fn: ctx.enclosing_fn,
                        file: ctx.file,
                        in_defer: true,
                        arena_depth: ctx.arena_depth,
                        region_tokens: ctx.region_tokens.clone(),
                        formal_indices: ctx.formal_indices.clone(),
                        parametric_formals: ctx.parametric_formals.clone(),
                        local_closures: ctx.local_closures.clone(),
                        local_record_fields: ctx.local_record_fields.clone(),
                        non_zero_locals: ctx.non_zero_locals.clone(),
                        active_post_defers: Vec::new(),
                        handlers: ctx.handlers.clone(),
                        user_file: ctx.user_file,
                    };
                    self.walk_expr(&mut defer_ctx, *body, all_fns);

                    // Normal exit or unwind panic in defer propagates to enclosing owner.
                    let defer_origin = RuleOrigin {
                        at: Some(stmt_span),
                        call: None,
                        cause: None,
                        detail: Some("defer cleanup".into()),
                        follow_premise: Some(0),
                    };
                    self.link_in_ctx(defer_owner, ctx, BKind::Gc, defer_origin.clone());
                    self.link_in_ctx(defer_owner, ctx, BKind::Alloc, defer_origin.clone());
                    self.link_in_ctx(defer_owner, ctx, BKind::Ctl, defer_origin.clone());
                    self.link_in_ctx(defer_owner, ctx, BKind::Blocking, defer_origin.clone());
                    self.link_in_ctx(defer_owner, ctx, BKind::Panic, defer_origin.clone());
                    self.link_in_ctx(defer_owner, ctx, BKind::Abort, defer_origin.clone());
                    self.link_in_ctx(defer_owner, ctx, BKind::Diverge, defer_origin);

                    // DOUBLE_PANIC abort rule:
                    // If already inside an outer defer, any panic in nested defer can abort;
                    // otherwise if BOTH defer body and post-defer scope can panic -> MayAbort!
                    let abort_origin = RuleOrigin {
                        at: Some(stmt_span),
                        call: None,
                        cause: Some(WitnessCause::DeferDoublePanic),
                        detail: Some("panic in defer during unwind".into()),
                        follow_premise: Some(0),
                    };
                    if ctx.in_defer {
                        self.link_in_ctx(defer_owner, ctx, BKind::Abort, abort_origin);
                    } else {
                        self.push_rule(
                            horn::Rule {
                                premises: vec![
                                    BFact {
                                        owner: defer_owner,
                                        kind: BKind::Panic,
                                    },
                                    BFact {
                                        owner: post_owner,
                                        kind: BKind::Panic,
                                    },
                                ],
                                conclusion: BFact {
                                    owner: ctx.owner,
                                    kind: BKind::Abort,
                                },
                            },
                            abort_origin,
                        );
                    }

                    self.defer_records.push((
                        stmt_span,
                        ctx.enclosing_fn,
                        defer_owner,
                        post_owner,
                        ctx.in_defer,
                    ));
                    ctx.active_post_defers.push(post_owner);
                }
                StmtKind::With(handler) => {
                    let scope = Span::new(ctx.file, stmt_span.start, block_span.end);
                    self.register_handler(ctx, handler, stmt_span, scope, all_fns);
                }
                StmtKind::WithExpr { desugared, .. } => {
                    self.walk_expr(ctx, *desugared, all_fns);
                    break;
                }
                StmtKind::Expr(expr) => {
                    self.walk_expr(ctx, *expr, all_fns);
                }
                StmtKind::Type(_)
                | StmtKind::Effect { .. }
                | StmtKind::EffectAlias { .. }
                | StmtKind::ModuleForbids(_)
                | StmtKind::Import(_)
                | StmtKind::Resource(_)
                | StmtKind::Error => {}
            }
        }

        ctx.active_post_defers.truncate(saved_post_defers);
        ctx.handlers.truncate(saved_handlers);
        ctx.local_closures = saved_closures;
        ctx.local_record_fields = saved_record_fields;
        ctx.non_zero_locals = saved_non_zero;
    }

    fn register_handler(
        &mut self,
        ctx: &mut WalkCtx,
        handler: &Handler,
        with_span: Span,
        scope: Span,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        self.walk_expr(ctx, handler.value, all_fns);
        if let Some(eff_def) = self.resolve_def(handler.operation.span)
            && matches!(
                self.program.hir.definition(eff_def).kind,
                DefinitionKind::Effect(_)
            )
        {
            let fields = self.inline_record_field_owners(ctx, handler.value);
            if ctx.user_file {
                let handler_span = self.ast(ctx.file).expr(handler.value).span;
                let eff_name = self.program.hir.definition(eff_def).name.value.clone();
                self.with_sites.push(WithSiteFact {
                    span: with_span,
                    enclosing: ctx.enclosing_fn,
                    op: eff_name,
                    scope,
                    handler_span,
                });
            }
            for op_id in self.program.hir.effect_operations(eff_def) {
                let op_short = &self.program.hir.definition(op_id).name.value;
                let orig_eff_id = self.program.hir.operation_effect(op_id).unwrap_or(eff_def);
                let orig_eff_name = &self.program.hir.definition(orig_eff_id).name.value;
                let handler_key = HandlerKey {
                    is_ctl: false,
                    op: format!("{orig_eff_name}::{op_short}"),
                };
                let field_owner = fields
                    .as_ref()
                    .and_then(|map| map.get(op_short))
                    .copied()
                    .flatten();
                ctx.handlers.push((handler_key, with_span, field_owner));
            }
            return;
        }
        let handler_owner = self.callable_owner(ctx, handler.value);
        let handler_key = HandlerKey::from_handler(handler);
        let handler_span = self.ast(ctx.file).expr(handler.value).span;
        let resolved_op = self.resolve_def(handler.operation.span);
        if handler.is_ctl {
            let is_abort_only = resolved_op
                .is_some_and(|op_id| self.program.hir.is_abort_only_ctl_operation(op_id));
            let is_tail_resumptive =
                self.is_strictly_tail_resumptive_ctl_handler(ctx.file, handler.value);
            if !is_abort_only && !is_tail_resumptive {
                self.seed_gc(
                    ctx,
                    with_span,
                    WitnessCause::CtlStack,
                    format!(
                        "`with ctl {}` handler requires coroutine stack (use abort-only `ctl ... -> never` or strictly tail-resumptive `k(...)` in `@no(gc)`)",
                        handler_key.op
                    ),
                );
            }
        }
        if let Some(op_id) = resolved_op
            && let Some(op_call) = self.program.callables.get(&op_id)
        {
            let forbids = op_call.effective_forbid_behaviors();
            if !forbids.is_empty() {
                let op_name = handler_key.label();
                let actual_opaque = self.program.types.get(&handler_span);
                for behavior in forbids {
                    let target = if let Some(owner) = handler_owner {
                        super::ForbidTarget::Owner(owner)
                    } else if matches!(actual_opaque, Some(Ty::Callable(c)) if c.forbids_behavior(behavior))
                    {
                        continue;
                    } else {
                        super::ForbidTarget::OpaqueMissing
                    };
                    self.forbid_checks.push(super::ForbidCheck {
                        span: handler_span,
                        behavior,
                        target,
                        message: format!(
                            "handler for `{op_name}` must satisfy `@no({})` required by effect declaration",
                            behavior.as_str()
                        ),
                        is_coercion: true,
                    });
                }
            }
        }
        if ctx.user_file {
            self.with_sites.push(WithSiteFact {
                span: with_span,
                enclosing: ctx.enclosing_fn,
                op: handler_key.label(),
                scope,
                handler_span,
            });
        }
        ctx.handlers.push((handler_key, with_span, handler_owner));
    }

    fn span_free_of_def(&self, span: Span, target: DefinitionId) -> bool {
        self.program
            .hir
            .references_within(span)
            .all(|(_, def)| def != target)
    }

    fn is_strictly_tail_resumptive_ctl_handler(&self, file: FileId, expr_id: ExprId) -> bool {
        let ast = self.ast(file);
        let mut cur = expr_id;
        while let Expr::Unary { op, value } = &ast.expr(cur).value
            && matches!(op.value.as_str(), "ref" | "^mut")
        {
            cur = *value;
        }
        let Expr::Closure { params, body, .. } = &ast.expr(cur).value else {
            return false;
        };
        let Some(last_param) = params.last() else {
            return false;
        };
        let k_id = if let Some(name) = &last_param.name {
            if name.value == "_" {
                return false;
            }
            let Some(def) = self.resolve_def(name.span) else {
                return false;
            };
            def
        } else {
            return false;
        };
        self.expr_is_strictly_tail_resumptive_ast(file, *body, k_id)
    }

    fn expr_is_strictly_tail_resumptive_ast(
        &self,
        file: FileId,
        expr_id: ExprId,
        k_id: DefinitionId,
    ) -> bool {
        let ast = self.ast(file);
        match &ast.expr(expr_id).value {
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && self.resolve_def(path.span) == Some(k_id)
                {
                    return args
                        .iter()
                        .all(|a| self.span_free_of_def(ast.expr(a.value).span, k_id));
                }
                false
            }
            Expr::Block {
                statements,
                helpers,
            } => {
                if !helpers.is_empty() {
                    return false;
                }
                let Some((&last, init)) = statements.split_last() else {
                    return false;
                };
                for &stmt_id in init {
                    let stmt = ast.stmt(stmt_id);
                    if matches!(
                        &stmt.value.kind,
                        StmtKind::Defer { .. } | StmtKind::With { .. }
                    ) || matches!(&stmt.value.kind, StmtKind::Binding(b) if b.fallback.is_some())
                    {
                        return false;
                    }
                    if !self.span_free_of_def(stmt.span, k_id) {
                        return false;
                    }
                }
                let StmtKind::Expr(tail) = ast.stmt(last).value.kind else {
                    return false;
                };
                self.expr_is_strictly_tail_resumptive_ast(file, tail, k_id)
            }
            Expr::If {
                condition,
                yes,
                no: Some(no),
                ..
            } => {
                let cond_free = condition.items.iter().all(|item| match item {
                    lang_syntax::syntax::ConditionItem::Expr(e)
                    | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                        self.span_free_of_def(ast.expr(*e).span, k_id)
                    }
                });
                cond_free
                    && self.expr_is_strictly_tail_resumptive_ast(file, *yes, k_id)
                    && self.expr_is_strictly_tail_resumptive_ast(file, *no, k_id)
            }
            Expr::Match { value, arms, .. } => {
                if !self.span_free_of_def(ast.expr(*value).span, k_id) || arms.is_empty() {
                    return false;
                }
                arms.iter().all(|arm| {
                    let guard_free = arm.guard.as_ref().is_none_or(|g| {
                        g.items.iter().all(|item| match item {
                            lang_syntax::syntax::ConditionItem::Expr(e)
                            | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                                self.span_free_of_def(ast.expr(*e).span, k_id)
                            }
                        })
                    });
                    guard_free && self.expr_is_strictly_tail_resumptive_ast(file, arm.body, k_id)
                })
            }
            Expr::GuardMatch { arms, .. } => {
                if arms.is_empty() {
                    return false;
                }
                arms.iter().all(|arm| match arm {
                    lang_syntax::syntax::GuardArm::Wildcard(body) => {
                        self.expr_is_strictly_tail_resumptive_ast(file, *body, k_id)
                    }
                    lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                        let cond_free = condition.items.iter().all(|item| match item {
                            lang_syntax::syntax::ConditionItem::Expr(e)
                            | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                                self.span_free_of_def(ast.expr(*e).span, k_id)
                            }
                        });
                        cond_free && self.expr_is_strictly_tail_resumptive_ast(file, *body, k_id)
                    }
                })
            }
            _ => false,
        }
    }

    fn inline_record_field_owners(
        &self,
        ctx: &WalkCtx,
        expr_id: ExprId,
    ) -> Option<BTreeMap<String, Option<Owner>>> {
        let mut cur = expr_id;
        while let Expr::Unary { op, value } = &self.ast(ctx.file).expr(cur).value
            && matches!(op.value.as_str(), "ref" | "^mut")
        {
            cur = *value;
        }
        let Expr::Record { fields, .. } = &self.ast(ctx.file).expr(cur).value else {
            return None;
        };
        let mut map = BTreeMap::new();
        for field in fields {
            let owner = if let Some(val) = field.value {
                self.callable_owner(ctx, val)
            } else if let Some(def_id) = self.resolve_def(field.name.span) {
                ctx.local_closures
                    .get(&def_id)
                    .copied()
                    .map(Owner::Closure)
                    .or_else(|| {
                        (self.program.hir.definition(def_id).kind == DefinitionKind::Function)
                            .then_some(Owner::Fn(def_id))
                    })
            } else {
                None
            };
            map.insert(field.name.value.clone(), owner);
        }
        Some(map)
    }

    pub(super) fn callable_owner(&self, ctx: &WalkCtx, expr_id: ExprId) -> Option<Owner> {
        let node = self.ast(ctx.file).expr(expr_id);
        match &node.value {
            Expr::Unary { op, value } if matches!(op.value.as_str(), "ref" | "^mut") => {
                self.callable_owner(ctx, *value)
            }
            Expr::Closure { .. } | Expr::Accessor(_) => Some(Owner::Closure(node.span)),
            Expr::Path(path) => {
                let def_id = self.resolve_def(path.span)?;
                if let Some(&closure_span) = ctx.local_closures.get(&def_id) {
                    Some(Owner::Closure(closure_span))
                } else if let Some(eff_id) = self.program.hir.operation_effect(def_id) {
                    let eff_name = &self.program.hir.definition(eff_id).name.value;
                    let op_short = &self.program.hir.definition(def_id).name.value;
                    let lookup_key = format!("{eff_name}::{op_short}");
                    ctx.handlers
                        .iter()
                        .rev()
                        .find(|(k, _, _)| k.op == lookup_key)
                        .and_then(|(_, _, owner)| *owner)
                        .or(Some(Owner::Fn(def_id)))
                } else if matches!(
                    self.program.hir.definition(def_id).kind,
                    DefinitionKind::Function | DefinitionKind::Primitive(_)
                ) {
                    Some(Owner::Fn(def_id))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub(super) fn walk_expr(
        &mut self,
        ctx: &mut WalkCtx,
        expr_id: ExprId,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        let node = self.ast(ctx.file).expr(expr_id);
        let span = node.span;
        match &node.value {
            Expr::Literal(lit) => {
                if lit.kind == lang_syntax::syntax::LiteralKind::Int
                    && !self.expr_fits_machine_int(span)
                    && !Self::int_literal_fits_machine_int(&lit.text)
                {
                    self.seed_gc(
                        ctx,
                        span,
                        WitnessCause::BigIntOverflow,
                        "integer literal exceeds 64-bit machine width (requires BigInt)",
                    );
                }
            }
            Expr::Path(_)
            | Expr::Unit
            | Expr::Quote(_)
            | Expr::Meta(_)
            | Expr::MetaBlock { .. }
            | Expr::Accessor(_)
            | Expr::Hole => {}
            Expr::Interpolated(parts) => {
                for part in parts {
                    if let StringPart::Interpolation(inner) = part {
                        self.walk_expr(ctx, *inner, all_fns);
                    }
                }
                self.seed_gc(
                    ctx,
                    span,
                    WitnessCause::GcAlloc,
                    "string interpolation allocates on the GC heap",
                );
            }
            Expr::Block {
                statements,
                helpers,
            } => {
                self.walk_block(ctx, statements, helpers, span, all_fns);
            }
            Expr::With {
                handlers,
                statements,
                helpers,
            } => {
                let saved = ctx.handlers.len();
                for handler in handlers {
                    self.register_handler(ctx, handler, span, span, all_fns);
                }
                self.walk_block(ctx, statements, helpers, span, all_fns);
                ctx.handlers.truncate(saved);
            }
            Expr::Derive { base, body, .. } => {
                self.walk_expr(ctx, *base, all_fns);
                self.walk_expr(ctx, *body, all_fns);
                let fits_stack = self
                    .program
                    .types
                    .get(&span)
                    .and_then(|t| self.program.flat_sret_bytes(t))
                    .is_some();
                if !fits_stack {
                    self.seed_gc(
                        ctx,
                        span,
                        WitnessCause::GcAlloc,
                        "`derive` on non-flat or >512B SharedObject allocates on the GC heap",
                    );
                }
            }
            Expr::Unary { op, value } => {
                self.walk_expr(ctx, *value, all_fns);
                if matches!(op.value.as_str(), "-" | "~")
                    && self
                        .program
                        .types
                        .get(&span)
                        .is_some_and(|t| t.erased_base() == Ty::Int)
                    && !self.expr_fits_machine_int(span)
                {
                    self.seed_gc(
                        ctx,
                        span,
                        WitnessCause::BigIntOverflow,
                        format!(
                            "unary `{}` on `int` not proved within 64-bit bounds (may allocate BigInt)",
                            op.value
                        ),
                    );
                }
            }
            Expr::Binary { op, left, right } => {
                let op_str = op.value.as_str();
                // Assignment to `map[k] = v` inserts safely without panicking; array `xs[i] = v` panics OOB.
                if op_str == "=" {
                    let mut is_sys_buf_flat_assign = false;
                    if let Expr::Index {
                        base,
                        index,
                        safe: false,
                    } = &self.ast(ctx.file).expr(*left).value
                    {
                        self.walk_expr(ctx, *base, all_fns);
                        self.walk_expr(ctx, *index, all_fns);
                        let left_span = self.ast(ctx.file).expr(*left).span;
                        let base_ty = self.program.types.get(&self.ast(ctx.file).expr(*base).span);
                        if let Some(bt) = base_ty
                            && matches!(
                                bt.erased_base(),
                                Ty::Adt(adt) if self.program.hir.is_sys_buffer(adt.definition)
                            )
                            && self
                                .program
                                .types
                                .get(&left_span)
                                .is_some_and(|t| !self.program.is_immediate_nogc_scalar(t))
                        {
                            is_sys_buf_flat_assign = true;
                        }
                        if matches!(base_ty.map(|t| t.erased_base()), Some(Ty::Map(..))) {
                            self.seed_gc(
                                ctx,
                                span,
                                WitnessCause::GcAlloc,
                                "map index assignment allocates on the GC heap",
                            );
                        } else if !self.program.proofs.proved_ops.contains(&left_span) {
                            self.seed_in_ctx(
                                ctx,
                                BKind::Panic,
                                RuleOrigin {
                                    at: Some(left_span),
                                    call: None,
                                    cause: Some(WitnessCause::IndexOob),
                                    detail: None,
                                    follow_premise: None,
                                },
                            );
                        }
                    } else {
                        self.walk_expr(ctx, *left, all_fns);
                    }
                    // Direct literal write `buf[i] = .{ ... }` / `buf[i] = Nom::(.{ ... })`
                    // stores field words directly without allocating a temporary record.
                    let mut walked_direct_record = false;
                    if is_sys_buf_flat_assign {
                        let mut rhs_inner = *right;
                        while let Expr::Wrap { args, .. } =
                            &self.ast(ctx.file).expr(rhs_inner).value
                        {
                            if let [single] = args.as_slice() {
                                rhs_inner = single.value;
                            } else {
                                break;
                            }
                        }
                        if let Expr::Record {
                            fields,
                            spread: None,
                            ..
                        } = &self.ast(ctx.file).expr(rhs_inner).value
                        {
                            let field_exprs: Vec<ExprId> =
                                fields.iter().filter_map(|f| f.value).collect();
                            for v in field_exprs {
                                self.walk_expr(ctx, v, all_fns);
                            }
                            walked_direct_record = true;
                        }
                    }
                    if !walked_direct_record {
                        self.walk_expr(ctx, *right, all_fns);
                    }
                    let left_span = self.ast(ctx.file).expr(*left).span;
                    if let Some(expected_ty) = self.program.types.get(&left_span).cloned() {
                        self.check_callable_coercion(
                            ctx,
                            *right,
                            &expected_ty,
                            "assignment target",
                        );
                    }
                    return;
                }
                self.walk_expr(ctx, *left, all_fns);
                self.walk_expr(ctx, *right, all_fns);
                let left_ty = self.program.types.get(&self.ast(ctx.file).expr(*left).span);
                match op_str {
                    "/" | "%" | "/=" | "%=" if matches!(left_ty, Some(Ty::Int) | None) => {
                        if !self.program.proofs.proved_ops.contains(&span) {
                            self.seed_in_ctx(
                                ctx,
                                BKind::Panic,
                                RuleOrigin {
                                    at: Some(span),
                                    call: None,
                                    cause: Some(WitnessCause::DivZero),
                                    detail: None,
                                    follow_premise: None,
                                },
                            );
                        }
                    }
                    "<<" | ">>" | "<<=" | ">>="
                        if !self.program.proofs.proved_ops.contains(&span) =>
                    {
                        self.seed_in_ctx(
                            ctx,
                            BKind::Panic,
                            RuleOrigin {
                                at: Some(span),
                                call: None,
                                cause: Some(WitnessCause::ShiftBounds),
                                detail: None,
                                follow_premise: None,
                            },
                        );
                    }
                    _ => {}
                }
                if matches!(
                    op_str,
                    "+" | "-"
                        | "*"
                        | "/"
                        | "%"
                        | "&"
                        | "|"
                        | "^"
                        | "<<"
                        | ">>"
                        | "+="
                        | "-="
                        | "*="
                        | "/="
                        | "%="
                ) && left_ty.is_some_and(|t| t.erased_base() == Ty::Int)
                    && !self.expr_fits_machine_int(span)
                {
                    self.seed_gc(
                        ctx,
                        span,
                        WitnessCause::BigIntOverflow,
                        format!(
                            "integer `{op_str}` result not proved within 64-bit bounds (may allocate BigInt)"
                        ),
                    );
                }
            }
            Expr::Cast { value, .. } => {
                self.walk_expr(ctx, *value, all_fns);
            }
            Expr::Pipeline { value, target, .. } => {
                self.walk_expr(ctx, *value, all_fns);
                let target_node = self.ast(ctx.file).expr(*target);
                match &target_node.value {
                    Expr::Call { callee, args } => {
                        let mut full_args = Vec::with_capacity(args.len() + 1);
                        full_args.push(*value);
                        for arg in args {
                            full_args.push(arg.value);
                        }
                        self.walk_call_like(ctx, span, *callee, &full_args, all_fns);
                    }
                    _ => {
                        self.walk_call_like(ctx, span, *target, &[*value], all_fns);
                    }
                }
            }
            Expr::Raw { base, .. } => self.walk_expr(ctx, *base, all_fns),
            Expr::Member { base, member, safe } => {
                // Direct field projection `buf[i].x` / `buf[i]._.ax` on `Sys::Buffer<FlatRecord>`
                // reads only the single field word without allocating an intermediate record.
                let mut direct_sys_buf_field = false;
                if !*safe && matches!(member, lang_syntax::syntax::Member::Name(_)) {
                    let mut inner = *base;
                    while let Expr::Raw {
                        base: next,
                        safe: false,
                    } = &self.ast(ctx.file).expr(inner).value
                    {
                        inner = *next;
                    }
                    let inner_node = self.ast(ctx.file).expr(inner);
                    if let Expr::Index {
                        base: buf_expr,
                        index,
                        safe: false,
                    } = &inner_node.value
                        && let Some(bt) = self
                            .program
                            .types
                            .get(&self.ast(ctx.file).expr(*buf_expr).span)
                        && matches!(
                            bt.erased_base(),
                            Ty::Adt(adt) if self.program.hir.is_sys_buffer(adt.definition)
                        )
                    {
                        let inner_span = inner_node.span;
                        let buf_expr = *buf_expr;
                        let index = *index;
                        self.walk_expr(ctx, buf_expr, all_fns);
                        self.walk_expr(ctx, index, all_fns);
                        if !self.program.proofs.proved_ops.contains(&inner_span) {
                            self.seed_in_ctx(
                                ctx,
                                BKind::Panic,
                                RuleOrigin {
                                    at: Some(inner_span),
                                    call: None,
                                    cause: Some(WitnessCause::IndexOob),
                                    detail: None,
                                    follow_premise: None,
                                },
                            );
                        }
                        direct_sys_buf_field = true;
                    }
                }
                if !direct_sys_buf_field {
                    self.walk_expr(ctx, *base, all_fns);
                }
                if let lang_syntax::syntax::Member::Computed(idx) = member {
                    self.walk_expr(ctx, *idx, all_fns);
                }
            }
            Expr::Index { base, index, safe } => {
                self.walk_expr(ctx, *base, all_fns);
                self.walk_expr(ctx, *index, all_fns);
                let is_slice = matches!(self.ast(ctx.file).expr(*index).value, Expr::Range { .. });
                let is_sys_buf = self
                    .program
                    .types
                    .get(&self.ast(ctx.file).expr(*base).span)
                    .is_some_and(|bt| {
                        matches!(
                            bt.erased_base(),
                            Ty::Adt(adt) if self.program.hir.is_sys_buffer(adt.definition)
                        )
                    });
                if is_slice {
                    self.seed_gc(
                        ctx,
                        span,
                        WitnessCause::GcAlloc,
                        "slicing allocates a new GC array/str/bytes copy",
                    );
                } else if *safe
                    && self
                        .program
                        .types
                        .get(&span)
                        .and_then(|t| self.program.flat_sret_bytes(t))
                        .is_none()
                {
                    self.seed_gc(
                        ctx,
                        span,
                        WitnessCause::GcAlloc,
                        "safe index result allocates a non-flat Option on the GC heap",
                    );
                } else if !*safe
                    && is_sys_buf
                    && self
                        .program
                        .types
                        .get(&span)
                        .is_some_and(|t| !self.program.is_immediate_nogc_scalar(t))
                {
                    self.seed_gc_alloc(
                        ctx,
                        span,
                        WitnessCause::GcAlloc,
                        "indexing composite Sys::Buffer<T> allocates a record copy outside Sys::Arena",
                    );
                }
                if !*safe && !self.program.proofs.proved_ops.contains(&span) {
                    self.seed_in_ctx(
                        ctx,
                        BKind::Panic,
                        RuleOrigin {
                            at: Some(span),
                            call: None,
                            cause: Some(WitnessCause::IndexOob),
                            detail: None,
                            follow_premise: None,
                        },
                    );
                }
            }
            Expr::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.walk_expr(ctx, *s, all_fns);
                }
                if let Some(e) = end {
                    self.walk_expr(ctx, *e, all_fns);
                }
            }
            Expr::Call { callee, args } => {
                let arg_ids: Vec<ExprId> = args.iter().map(|a| a.value).collect();
                self.walk_call_like(ctx, span, *callee, &arg_ids, all_fns);
            }
            Expr::Wrap { args, .. } => {
                for arg in args {
                    self.walk_expr(ctx, arg.value, all_fns);
                }
                if args.len() >= 2 {
                    let ty = self.program.types.get(&span);
                    if ty.and_then(|t| self.program.flat_sret_bytes(t)).is_some()
                        || self.expr_flat_sret_bytes(ctx.file, expr_id).is_some()
                    {
                        // Zero-GC flat stack/`sret` composite (`<= 512` bytes).
                    } else {
                        match ty.and_then(|t| self.program.is_flat_nogc_layout(t)) {
                            Some(true) => {
                                self.seed_gc_alloc(
                                    ctx,
                                    span,
                                    WitnessCause::GcAlloc,
                                    "multi-field nominal wrapper exceeds 512-byte stack sret limit outside Sys::Arena",
                                );
                            }
                            Some(false) => {
                                self.seed_gc(
                                    ctx,
                                    span,
                                    WitnessCause::GcAlloc,
                                    "constructing non-flat nominal wrapper allocates on the GC heap",
                                );
                            }
                            None => {}
                        }
                    }
                }
            }
            Expr::Record { fields, spread, .. } => {
                for field in fields {
                    if let Some(v) = field.value {
                        self.walk_expr(ctx, v, all_fns);
                    }
                }
                if let Some(spread_id) = spread {
                    self.walk_expr(ctx, *spread_id, all_fns);
                }
                let ty = self.program.types.get(&span);
                if ty.and_then(|t| self.program.flat_sret_bytes(t)).is_some()
                    || self.expr_flat_sret_bytes(ctx.file, expr_id).is_some()
                {
                    // Zero-GC flat stack/`sret` record (`<= 512` bytes).
                } else {
                    match ty.and_then(|t| self.program.is_flat_arena_layout(t)) {
                        Some(true) => {
                            self.seed_gc_alloc(
                                ctx,
                                span,
                                WitnessCause::GcAlloc,
                                "record exceeds 512-byte stack sret limit outside Sys::Arena",
                            );
                        }
                        Some(false) => {
                            self.seed_gc(
                                ctx,
                                span,
                                WitnessCause::GcAlloc,
                                "constructing non-flat record allocates on the GC heap",
                            );
                        }
                        None => {}
                    }
                }
            }
            Expr::Array(items) => {
                let elem_expected =
                    self.program
                        .types
                        .get(&span)
                        .and_then(|ty| match ty.base_ty() {
                            Ty::Array(m) => Some(m.ty.clone()),
                            _ => None,
                        });
                for &item in items {
                    self.walk_expr(ctx, item, all_fns);
                    if let Some(elem_ty) = &elem_expected {
                        self.check_callable_coercion(ctx, item, elem_ty, "array element type");
                    }
                }
                if self.stack_arrays.init_len.contains_key(&span) {
                    // Fixed-size non-escaping compile-time scalar array (`Instruction::StackArrayInit`).
                } else {
                    match elem_expected
                        .as_ref()
                        .and_then(|et| self.program.is_flat_nogc_layout(et))
                    {
                        Some(true) | None => {
                            self.seed_gc_alloc(
                                ctx,
                                span,
                                WitnessCause::GcAlloc,
                                "constructing array allocates on the GC heap outside Sys::Arena",
                            );
                        }
                        Some(false) => {
                            self.seed_gc(
                                ctx,
                                span,
                                WitnessCause::GcAlloc,
                                "constructing non-flat array allocates on the GC heap",
                            );
                        }
                    }
                }
            }
            Expr::Tuple(items) => {
                for &item in items {
                    self.walk_expr(ctx, item, all_fns);
                }
                if !items.is_empty() {
                    let ty = self.program.types.get(&span);
                    if ty.and_then(|t| self.program.flat_sret_bytes(t)).is_some()
                        || self.expr_flat_sret_bytes(ctx.file, expr_id).is_some()
                    {
                        // Zero-GC flat stack/`sret` tuple (`<= 512` bytes).
                    } else {
                        match ty.and_then(|t| self.program.is_flat_nogc_layout(t)) {
                            Some(true) => {
                                self.seed_gc_alloc(
                                    ctx,
                                    span,
                                    WitnessCause::GcAlloc,
                                    "tuple exceeds 512-byte stack sret limit outside Sys::Arena",
                                );
                            }
                            Some(false) => {
                                self.seed_gc(
                                    ctx,
                                    span,
                                    WitnessCause::GcAlloc,
                                    "constructing non-flat tuple allocates on the GC heap",
                                );
                            }
                            None => {}
                        }
                    }
                }
            }
            Expr::Map(entries) => {
                for &(k, v) in entries {
                    self.walk_expr(ctx, k, all_fns);
                    self.walk_expr(ctx, v, all_fns);
                }
                self.seed_gc(
                    ctx,
                    span,
                    WitnessCause::GcAlloc,
                    "constructing map allocates on the GC heap",
                );
            }
            Expr::If {
                is_meta,
                condition,
                yes,
                no,
            } => {
                if *is_meta && let Some(&branch) = self.program.staging.meta_if_decisions.get(&span)
                {
                    if branch {
                        self.walk_expr(ctx, *yes, all_fns);
                    } else if let Some(no_expr) = no {
                        self.walk_expr(ctx, *no_expr, all_fns);
                    }
                    return;
                }
                self.walk_condition(ctx, condition, all_fns);
                self.walk_expr(ctx, *yes, all_fns);
                if let Some(no_expr) = no {
                    self.walk_expr(ctx, *no_expr, all_fns);
                }
            }
            Expr::RecurLoop {
                allow_diverge,
                inits,
                spec,
                body,
                exit,
            } => {
                for init in inits {
                    self.walk_expr(ctx, init.value, all_fns);
                }
                if !self.program.proofs.proved_terminating_loops.contains(&span) {
                    self.seed_in_ctx(
                        ctx,
                        BKind::Diverge,
                        RuleOrigin {
                            at: Some(span),
                            call: None,
                            cause: Some(WitnessCause::Loop),
                            detail: None,
                            follow_premise: None,
                        },
                    );
                    self.direct_diverges.push(DirectBehaviorSite {
                        span,
                        enclosing_fn: ctx.enclosing_fn,
                        cause: WitnessCause::Loop,
                        detail: Some(if *allow_diverge {
                            "explicit `recur @diverge` loop".into()
                        } else {
                            "unproved `recur` loop".into()
                        }),
                        explicit: *allow_diverge,
                    });
                }
                self.walk_block(ctx, &[], &spec.helpers, span, all_fns);
                self.walk_expr(ctx, *body, all_fns);
                if let Some(exit) = exit {
                    self.walk_expr(ctx, *exit, all_fns);
                }
            }
            Expr::RecurIn {
                source, spec, body, ..
            } => {
                self.walk_expr(ctx, *source, all_fns);
                self.walk_block(ctx, &[], &spec.helpers, span, all_fns);
                self.walk_expr(ctx, *body, all_fns);
            }
            Expr::ArrayComp { source, body, .. } => {
                self.walk_expr(ctx, *source, all_fns);
                self.walk_expr(ctx, *body, all_fns);
                if self.stack_arrays.init_len.contains_key(&span) {
                    // Fixed-size non-escaping compile-time scalar array (`Instruction::StackArrayInit`).
                } else {
                    let elem_flat =
                        self.program
                            .types
                            .get(&span)
                            .and_then(|ty| match ty.base_ty() {
                                Ty::Array(m) => self.program.is_flat_nogc_layout(&m.ty),
                                _ => None,
                            });
                    match elem_flat {
                        Some(true) | None => {
                            self.seed_gc_alloc(
                                ctx,
                                span,
                                WitnessCause::GcAlloc,
                                "array comprehension allocates on the GC heap outside Sys::Arena",
                            );
                        }
                        Some(false) => {
                            self.seed_gc(
                                ctx,
                                span,
                                WitnessCause::GcAlloc,
                                "non-flat array comprehension allocates on the GC heap",
                            );
                        }
                    }
                }
            }
            Expr::MapComp {
                source, key, value, ..
            } => {
                self.walk_expr(ctx, *source, all_fns);
                self.walk_expr(ctx, *key, all_fns);
                self.walk_expr(ctx, *value, all_fns);
                self.seed_gc(
                    ctx,
                    span,
                    WitnessCause::GcAlloc,
                    "map comprehension allocates on the GC heap",
                );
            }
            Expr::RecurJump { args } => {
                for arg in args {
                    self.walk_expr(ctx, arg.value, all_fns);
                }
            }
            Expr::Match {
                is_meta,
                value,
                arms,
                ..
            } => {
                if *is_meta
                    && let Some(&chosen) = self.program.staging.meta_match_decisions.get(&span)
                    && let Some(arm) = arms.get(chosen)
                {
                    self.walk_expr(ctx, arm.body, all_fns);
                    return;
                }
                self.walk_expr(ctx, *value, all_fns);
                for arm in arms {
                    self.walk_pattern_exprs(ctx, arm.pattern, all_fns);
                    if let Some(guard) = &arm.guard {
                        self.walk_condition(ctx, guard, all_fns);
                    }
                    self.walk_expr(ctx, arm.body, all_fns);
                }
            }
            Expr::GuardMatch { is_meta, arms } => {
                if *is_meta
                    && let Some(&chosen) = self.program.staging.meta_match_decisions.get(&span)
                    && let Some(arm) = arms.get(chosen)
                {
                    match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(body) => {
                            self.walk_expr(ctx, *body, all_fns);
                        }
                        lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                            if condition.has_let() {
                                self.walk_condition(ctx, condition, all_fns);
                            }
                            self.walk_expr(ctx, *body, all_fns);
                        }
                    }
                    return;
                }
                for arm in arms {
                    match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(body) => {
                            self.walk_expr(ctx, *body, all_fns);
                        }
                        lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                            self.walk_condition(ctx, condition, all_fns);
                            self.walk_expr(ctx, *body, all_fns);
                        }
                    }
                }
            }
            Expr::Closure {
                params,
                obligations,
                body,
            } => {
                self.walk_closure_expr(ctx, span, params, obligations, *body, 0, all_fns);
            }
            Expr::In { value, target, .. } => {
                self.walk_expr(ctx, *value, all_fns);
                match target {
                    lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                        for &bound in start.iter().chain(end) {
                            self.walk_expr(ctx, bound, all_fns);
                        }
                    }
                    lang_syntax::syntax::InTarget::Expr(t) => {
                        self.walk_expr(ctx, *t, all_fns);
                    }
                }
            }
            Expr::Transfer { value, .. } => {
                if let Some(v) = value {
                    self.walk_expr(ctx, *v, all_fns);
                    if let Some(fn_id) = ctx.enclosing_fn
                        && let Some(call) = self.program.callables.get(&fn_id)
                    {
                        let ret_ty = call.result.clone();
                        self.check_callable_coercion(ctx, *v, &ret_ty, "return type");
                    }
                }
            }
            Expr::DynamicMember { member, args, .. } => {
                self.walk_expr(ctx, *member, all_fns);
                for arg in args.iter().flatten() {
                    self.walk_expr(ctx, arg.value, all_fns);
                }
            }
            Expr::MappedRecord {
                iterable, value, ..
            }
            | Expr::MappedTuple {
                iterable, value, ..
            } => {
                self.walk_expr(ctx, *iterable, all_fns);
                self.walk_expr(ctx, *value, all_fns);
                let ty = self.program.types.get(&span);
                let val_span = self.ast(ctx.file).expr(*value).span;
                let val_ty = self.program.types.get(&val_span);
                let is_flat_mapped = ty.and_then(|t| self.program.flat_sret_bytes(t)).is_some()
                    || val_ty.is_some_and(|vt| {
                        self.program.is_immediate_nogc_scalar(vt)
                            || self.program.flat_sret_bytes(vt).is_some()
                    });
                if !is_flat_mapped {
                    self.seed_gc(
                        ctx,
                        span,
                        WitnessCause::GcAlloc,
                        "mapped composite allocates on the GC heap",
                    );
                }
            }
        }
    }

    fn walk_pattern_exprs(
        &mut self,
        ctx: &mut WalkCtx,
        pat: lang_syntax::syntax::PatternId,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        let ast = self.ast(ctx.file);
        match &ast.pattern(pat).value {
            Pattern::Range { start, end, .. } => {
                let bounds: Vec<_> = start.iter().chain(end).copied().collect();
                for bound in bounds {
                    self.walk_expr(ctx, bound, all_fns);
                }
            }
            Pattern::Tuple(items)
            | Pattern::Or(items)
            | Pattern::Wrap(_, items)
            | Pattern::Slice {
                elements: items, ..
            } => {
                let items = items.clone();
                for item in items {
                    self.walk_pattern_exprs(ctx, item, all_fns);
                }
            }
            Pattern::Constructor(_, Some(items)) => {
                let items = items.clone();
                for item in items {
                    self.walk_pattern_exprs(ctx, item, all_fns);
                }
            }
            Pattern::Record { fields, .. } => {
                let pats: Vec<_> = fields.iter().filter_map(|f| f.pattern).collect();
                for p in pats {
                    self.walk_pattern_exprs(ctx, p, all_fns);
                }
            }
            Pattern::Subset { binding, .. }
            | Pattern::Typed {
                pattern: binding, ..
            } => {
                let b = *binding;
                self.walk_pattern_exprs(ctx, b, all_fns);
            }
            Pattern::Wildcard
            | Pattern::Unit
            | Pattern::Literal(_)
            | Pattern::Binding(..)
            | Pattern::Rest(_)
            | Pattern::RangeBind { .. }
            | Pattern::Constructor(_, None)
            | Pattern::Type(_)
            | Pattern::TypeBinding(_) => {}
        }
    }

    fn walk_condition(
        &mut self,
        ctx: &mut WalkCtx,
        condition: &Condition,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        for item in &condition.items {
            match item {
                lang_syntax::syntax::ConditionItem::Expr(e) => {
                    self.walk_expr(ctx, *e, all_fns);
                }
                lang_syntax::syntax::ConditionItem::Let {
                    pattern, value: e, ..
                } => {
                    self.walk_expr(ctx, *e, all_fns);
                    self.walk_pattern_exprs(ctx, *pattern, all_fns);
                }
            }
        }
    }

    fn collect_closure_captures(&self, closure_span: Span) -> Vec<String> {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        if let Some(entries) = self.analysis.closure_captures.get(&closure_span) {
            for &(decl_span, mode) in entries {
                if !seen.insert(decl_span) {
                    continue;
                }
                let name = self
                    .program
                    .hir
                    .definitions()
                    .find(|(_, d)| d.name.span == decl_span)
                    .map(|(_, d)| d.name.value.clone());
                if let Some(name) = name {
                    let prefix = match mode {
                        Mode::Mut => "mut ",
                        Mode::Shared => "^mut ",
                        Mode::Ref => "ref ",
                        Mode::New => "new ",
                        _ => "",
                    };
                    out.push(format!("{prefix}{name}"));
                }
            }
        }
        out
    }

    pub(super) fn factory_record_fields(
        &mut self,
        fn_id: DefinitionId,
    ) -> BTreeMap<String, FactoryFieldTarget> {
        if let Some(cached) = self.factory_record_fields.get(&fn_id) {
            return cached.clone();
        }
        let mut fields_out = BTreeMap::new();
        let def = self.program.hir.definition(fn_id);
        if def.kind == DefinitionKind::Function
            && let Some(stmt_id) = def.stmt
        {
            let file = def.name.span.file;
            let ast = self.ast(file);
            if let StmtKind::Function(function) = &ast.stmt(stmt_id).value.kind
                && let Some(body) = function.body
                && !expr_contains_transfer(ast, body)
                && let Some(rec_expr) = peel_trailing_record_expr(ast, body)
            {
                let allow_closures = !function.is_meta
                    && self.program.callables.get(&fn_id).is_some_and(|sig| {
                        sig.parameters
                            .iter()
                            .all(|p| !crate::check::carries_callable(self.program, &p.ty))
                    });
                fields_out = self.extract_record_literal_fields(file, rec_expr, allow_closures);
            }
        }
        self.factory_record_fields.insert(fn_id, fields_out.clone());
        fields_out
    }

    fn is_self_contained_inline_closure(&self, span: Span) -> bool {
        let Some(Ty::Callable(c)) = self.program.types.get(&span) else {
            return false;
        };
        let has_callable_param = c
            .parameters
            .iter()
            .any(|p| crate::check::carries_callable(self.program, &p.ty));
        let has_non_io_effects = c.effect_heads().any(|e| e != "io")
            || c.open_effects
            || c.direct_open_effects
            || !c.effect_vars.is_empty()
            || !c.effect_infers.is_empty();
        !has_callable_param && !has_non_io_effects
    }

    fn extract_record_literal_fields(
        &self,
        file: FileId,
        expr_id: ExprId,
        allow_closures: bool,
    ) -> BTreeMap<String, FactoryFieldTarget> {
        let ast = self.ast(file);
        let Expr::Record {
            fields,
            spread: None,
            ..
        } = &ast.expr(expr_id).value
        else {
            return BTreeMap::new();
        };
        let mut map = BTreeMap::new();
        for field in fields {
            if let Some(mut val) = field.value {
                while let Expr::Unary { op, value } = &ast.expr(val).value
                    && matches!(op.value.as_str(), "ref" | "^mut" | "mut")
                {
                    val = *value;
                }
                let val_node = ast.expr(val);
                match &val_node.value {
                    Expr::Path(path) => {
                        if let Some(target_id) = self.resolve_def(path.span)
                            && self.program.hir.definition(target_id).kind
                                == DefinitionKind::Function
                        {
                            map.insert(field.name.value.clone(), FactoryFieldTarget::Fn(target_id));
                        }
                    }
                    Expr::Closure { .. } | Expr::Accessor(_)
                        if allow_closures
                            && self.is_self_contained_inline_closure(val_node.span) =>
                    {
                        map.insert(
                            field.name.value.clone(),
                            FactoryFieldTarget::Closure(val_node.span),
                        );
                    }
                    _ => {}
                }
            } else if let Some(target_id) = self.resolve_def(field.name.span)
                && self.program.hir.definition(target_id).kind == DefinitionKind::Function
            {
                map.insert(field.name.value.clone(), FactoryFieldTarget::Fn(target_id));
            }
        }
        map
    }

    fn resolve_record_expr_fields(
        &mut self,
        ctx: &WalkCtx,
        expr_id: ExprId,
    ) -> Option<BTreeMap<String, KnownFieldTarget>> {
        let file = ctx.file;
        let ast = self.ast(file);
        let mut cur = expr_id;
        while let Expr::Unary { op, value } = &ast.expr(cur).value
            && matches!(op.value.as_str(), "ref" | "^mut" | "mut")
        {
            cur = *value;
        }
        if let Expr::Wrap { args, .. } = &ast.expr(cur).value
            && let [arg] = args.as_slice()
        {
            cur = arg.value;
        }
        match &ast.expr(cur).value {
            Expr::Record { spread: None, .. } => {
                let allow_closures = ctx.parametric_formals.iter().all(|id| {
                    self.program
                        .bindings
                        .get(id)
                        .is_some_and(|ty| !crate::check::carries_callable(self.program, ty))
                });
                let fns = self.extract_record_literal_fields(file, cur, allow_closures);
                (!fns.is_empty()).then(|| {
                    fns.into_iter()
                        .map(|(k, v)| {
                            let target = match v {
                                FactoryFieldTarget::Fn(id) => KnownFieldTarget::Fn(id),
                                FactoryFieldTarget::Closure(sp) => KnownFieldTarget::Closure(sp),
                            };
                            (k, target)
                        })
                        .collect()
                })
            }
            Expr::Call { callee, .. } => {
                let Expr::Path(path) = &ast.expr(*callee).value else {
                    return None;
                };
                let fn_id = self.resolve_def(path.span)?;
                if self.program.hir.definition(fn_id).kind != DefinitionKind::Function {
                    return None;
                }
                if let Some(imported) = self.imports.behaviors.get(&fn_id) {
                    if imported.returned_fields.is_empty() {
                        return None;
                    }
                    return Some(
                        imported
                            .returned_fields
                            .iter()
                            .map(|(k, v)| (k.clone(), KnownFieldTarget::Imported(v.clone())))
                            .collect(),
                    );
                }
                let fns = self.factory_record_fields(fn_id);
                (!fns.is_empty()).then(|| {
                    fns.into_iter()
                        .map(|(k, v)| {
                            let target = match v {
                                FactoryFieldTarget::Fn(id) => KnownFieldTarget::Fn(id),
                                FactoryFieldTarget::Closure(sp) => KnownFieldTarget::Closure(sp),
                            };
                            (k, target)
                        })
                        .collect()
                })
            }
            _ => None,
        }
    }

    pub(super) fn is_non_var_record_field(&self, binding_id: DefinitionId, field: &str) -> bool {
        let Some(ty) = self.program.bindings.get(&binding_id) else {
            return false;
        };
        let unwrapped = self.program.unwrap_wrapper(&ty.erased_base());
        let Ty::Record(fields, _) = unwrapped.erased_base() else {
            return false;
        };
        fields
            .get(field)
            .is_some_and(|member| !member.mode.variable)
    }

    fn collect_closure_effect_ops(&self, closure_span: Span) -> Vec<String> {
        let mut ops = BTreeSet::new();
        if let Some(Ty::Callable(c)) = self.program.types.get(&closure_span) {
            for eff in &c.effects {
                if eff == "io" {
                    ops.insert("@io".into());
                } else {
                    ops.insert(format!("@{eff}"));
                }
            }
            for var in &c.effect_vars {
                let name = &self.program.hir.definition(*var).name.value;
                ops.insert(format!("@{name}"));
            }
            if c.open_effects {
                ops.insert("@".into());
            } else if c.direct_open_effects {
                ops.insert("@fn".into());
            }
        }
        ops.into_iter().collect()
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn walk_closure_expr(
        &mut self,
        ctx: &WalkCtx,
        span: Span,
        params: &[lang_syntax::syntax::Parameter],
        obligations: &lang_syntax::syntax::Obligations,
        body: ExprId,
        arena_depth: usize,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        let closure_owner = Owner::Closure(span);
        if let Some(Ty::Callable(call)) = self.program.types.get(&span) {
            let default_span = obligations.forbids.first().map_or(span, |p| p.span);
            for behavior in call.effective_forbid_behaviors() {
                let bspan = obligations
                    .forbids
                    .iter()
                    .find(|p| {
                        p.segments.first().is_some_and(|s| {
                            p.segments.len() == 1 && s.name.value == behavior.as_str()
                        })
                    })
                    .map_or(default_span, |p| p.span);
                self.forbid_checks.push(super::ForbidCheck {
                    span: bspan,
                    behavior,
                    target: super::ForbidTarget::Owner(closure_owner),
                    message: format!(
                        "closure declares `@no({})` but may trigger `@{}`",
                        behavior.as_str(),
                        behavior.as_str()
                    ),
                    is_coercion: false,
                });
            }
        }
        let mut formal_indices = BTreeMap::new();
        let mut parametric_formals = ctx.parametric_formals.clone();
        for (idx, param) in params.iter().enumerate() {
            if let Some(name) = &param.name
                && let Some(id) = self.resolve_def(name.span)
            {
                formal_indices.insert(id, idx);
                parametric_formals.insert(id);
            }
        }
        let mut closure_ctx = WalkCtx {
            owner: closure_owner,
            enclosing_fn: ctx.enclosing_fn,
            file: ctx.file,
            in_defer: false,
            arena_depth,
            region_tokens: ctx.region_tokens.clone(),
            formal_indices,
            parametric_formals,
            local_closures: BTreeMap::new(),
            local_record_fields: ctx.local_record_fields.clone(),
            non_zero_locals: BTreeSet::new(),
            active_post_defers: Vec::new(),
            handlers: Vec::new(),
            user_file: ctx.user_file,
        };
        self.walk_expr(&mut closure_ctx, body, all_fns);

        if ctx.user_file {
            let captures = self.collect_closure_captures(span);
            let effect_ops = self.collect_closure_effect_ops(span);
            self.closures_meta.push(ClosureMeta {
                span,
                enclosing: ctx.enclosing_fn,
                captures,
                effect_ops,
            });
        }
    }

    pub(super) fn intrinsic_may_gc(intrinsic: Intrinsic) -> bool {
        use Intrinsic::*;
        !matches!(
            intrinsic,
            Len | Panic
                | UnwindCtl
                | NumericToFloat
                | NumericF32ToF64
                | NumericF64ToF32
                | NumericF32ToBits
                | NumericF32FromBits
                | NumericF64ToBits
                | NumericF64FromBits
                | MathFloor
                | MathCeil
                | MathRound
                | MathTrunc
                | MathSqrt
                | MathPow
                | MathExp
                | MathLn
                | MathSin
                | MathCos
                | MathTan
                | MathAtan2
                | ArraySwap
                | ArrayReverse
                | ArraySort
                | FfiSameHandle
                | TimeNowMs
                | TimeNowNs
                | TimeSleepMs
                | ReflectTupleLen
                | ReflectTypeAttrs
                | ReflectFieldAttrs
                | ReflectSumAttrs
                | ReflectFnAttrs
                | ReflectEffOps
                | ReflectEffOpAttrs
                | ReflectSubFnNames
                | ReflectSubFnAttrs
                | ReflectDefaultValue
                | ReflectTypeKind
                | ReflectIsSharedObject
                | ReflectIsLinear
                | ReflectIsFlat
                | ReflectSizeOf
                | ReflectAlignOf
                | ReflectOffsetOf
                | PlatformTargetOs
                | PlatformTargetArch
                | PlatformTargetName
                | TypeName
                | Fields
                | SumCases
                | MetaDispatch
                | SysBufAlloc
                | SysBufWrap
                | SysBufFree
                | SysBufGet
                | SysBufSet
                | SysBufFill
                | SysBufCopyFrom
                | SysBufCopyWithin
                | SysBufEqual
                | SysBufResize
                | SysArenaNew
                | SysArenaUsed
                | SysArenaCap
                | SysArenaFree
                | SysArenaFixed
                | SysArenaFrame
                | SysArenaScoped
                | SysArenaCurrent
                | SysArenaInRegion
                | SysWriteBuf
                | SysReadBuf
                | SysFdOpen
                | SysFdClose
                | SysFdPoll
                | SysFdIoctl
                | SysClzU32
                | SysCtzU32
                | SysPopcountU32
                | SysClzU64
                | SysCtzU64
                | SysPopcountU64
                | SysWrappingAddU64
                | SysWrappingSubU64
                | SysWrappingMulU64
                | SysSaturatingAddU64
                | SysSaturatingSubU64
                | SysRotlU64
                | SysRotrU64
                | SysBswapU64
                | SysReverseBitsU64
                | SysExit
                | ArrayWithSplitMut
                | MetaIsThreadLocal
                | AtomicWithU64
                | AtomicWithI64
                | AtomicWithBool
                | AtomicAllocU64
                | AtomicAllocI64
                | AtomicAllocBool
                | AtomicFree
                | AtomicLoadU64
                | AtomicStoreU64
                | AtomicSwapU64
                | AtomicFetchAddU64
                | AtomicFetchSubU64
                | AtomicCasU64
                | AtomicLoadI64
                | AtomicStoreI64
                | AtomicSwapI64
                | AtomicFetchAddI64
                | AtomicFetchSubI64
                | AtomicCasI64
                | AtomicLoadBool
                | AtomicStoreBool
                | AtomicSwapBool
                | AtomicCasBool
                | AtomicFence
                | ParJoin
                | ParAvailable
                | SyncFenceRaw
                | MutexCreate
                | MutexWith
                | MutexLock
                | MutexTryLock
                | MutexGet
                | MutexSet
                | MutexFree
                | ChanBounded
                | ChanSend
                | ChanSendNew
                | ChanTrySend
                | ChanTrySendNew
                | ChanRecv
                | ChanRecvNew
                | ChanTryRecv
                | ChanCloseTx
                | ChanCloseRx
                | RingSubmitRead
                | RingSubmitWrite
                | RingWait
                | RingFinish
                | RingCancel
        )
    }

    pub(super) fn intrinsic_may_os_alloc(intrinsic: Intrinsic) -> bool {
        matches!(
            intrinsic,
            Intrinsic::SysBufAlloc
                | Intrinsic::SysBufResize
                | Intrinsic::SysArenaNew
                | Intrinsic::SysArenaFrame
                | Intrinsic::SysArenaScoped
                | Intrinsic::AtomicAllocU64
                | Intrinsic::AtomicAllocI64
                | Intrinsic::AtomicAllocBool
                | Intrinsic::MutexCreate
                | Intrinsic::MutexWith
                | Intrinsic::ChanBounded
        )
    }

    pub(super) fn intrinsic_may_blocking(intrinsic: Intrinsic) -> bool {
        use Intrinsic::*;
        matches!(
            intrinsic,
            Print
                | Eprint
                | ReadStdinBytes
                | ReadStdinLine
                | ReadStdinExact
                | FsReadBytes
                | FsWriteBytes
                | FsReadDir
                | FsMetadata
                | FsCanonicalize
                | FsCreateDirAll
                | FsRemoveFile
                | FsRemoveDirAll
                | FsRename
                | FsMakeTempDir
                | ProcRun
                | ProcSpawn
                | ProcWait
                | TimeSleepMs
                | SysWriteBuf
                | SysReadBuf
                | SysFdOpen
                | SysFdClose
                | SysFdPoll
                | SysFdIoctl
                | NetDnsResolve
                | NetTcpConnect
                | NetTcpListen
                | NetTcpAccept
                | NetTcpRead
                | NetTcpWrite
                | NetUdpBind
                | NetUdpSendTo
                | NetUdpRecvFrom
                | ChanSend
                | ChanSendNew
                | ChanRecv
                | ChanRecvNew
                | RingWait
        )
    }
}

fn peel_trailing_record_expr(ast: &Ast, mut cur: ExprId) -> Option<ExprId> {
    loop {
        match &ast.expr(cur).value {
            Expr::Block { statements, .. } => {
                let last_stmt = *statements.last()?;
                let StmtKind::Expr(expr) = &ast.stmt(last_stmt).value.kind else {
                    return None;
                };
                cur = *expr;
            }
            Expr::Wrap { args, .. } => {
                let [arg] = args.as_slice() else {
                    return None;
                };
                cur = arg.value;
            }
            Expr::Record { spread: None, .. } => return Some(cur),
            _ => return None,
        }
    }
}

fn stmt_contains_transfer(ast: &Ast, stmt_id: StmtId) -> bool {
    match &ast.stmt(stmt_id).value.kind {
        StmtKind::Function(_)
        | StmtKind::Sub { .. }
        | StmtKind::Decl { .. }
        | StmtKind::Type(_)
        | StmtKind::Effect { .. }
        | StmtKind::EffectAlias { .. }
        | StmtKind::ModuleForbids(_)
        | StmtKind::Import(_)
        | StmtKind::Resource(_)
        | StmtKind::Error => false,
        StmtKind::Binding(binding) => {
            binding
                .value
                .is_some_and(|e| expr_contains_transfer(ast, e))
                || binding
                    .fallback
                    .is_some_and(|e| expr_contains_transfer(ast, e))
        }
        StmtKind::Defer(body) | StmtKind::Expr(body) => expr_contains_transfer(ast, *body),
        StmtKind::With(handler) => expr_contains_transfer(ast, handler.value),
        StmtKind::WithExpr { desugared, .. } => expr_contains_transfer(ast, *desugared),
    }
}

fn condition_contains_transfer(ast: &Ast, condition: &Condition) -> bool {
    condition.items.iter().any(|item| match item {
        lang_syntax::syntax::ConditionItem::Expr(e)
        | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
            expr_contains_transfer(ast, *e)
        }
    })
}

fn expr_contains_transfer(ast: &Ast, expr_id: ExprId) -> bool {
    match &ast.expr(expr_id).value {
        Expr::Transfer { .. } => true,
        Expr::Path(_)
        | Expr::Unit
        | Expr::Literal(_)
        | Expr::Quote(_)
        | Expr::Meta(_)
        | Expr::MetaBlock { .. }
        | Expr::Accessor(_)
        | Expr::Closure { .. }
        | Expr::Hole => false,
        Expr::Interpolated(parts) => parts.iter().any(|p| match p {
            StringPart::Text(_) => false,
            StringPart::Interpolation(e) => expr_contains_transfer(ast, *e),
        }),
        Expr::Block { statements, .. } => {
            statements.iter().any(|&s| stmt_contains_transfer(ast, s))
        }
        Expr::With {
            handlers,
            statements,
            ..
        } => {
            handlers
                .iter()
                .any(|h| expr_contains_transfer(ast, h.value))
                || statements.iter().any(|&s| stmt_contains_transfer(ast, s))
        }
        Expr::Derive { base, body, .. } => {
            expr_contains_transfer(ast, *base) || expr_contains_transfer(ast, *body)
        }
        Expr::Unary { value, .. } | Expr::Cast { value, .. } | Expr::Raw { base: value, .. } => {
            expr_contains_transfer(ast, *value)
        }
        Expr::Binary { left, right, .. } => {
            expr_contains_transfer(ast, *left) || expr_contains_transfer(ast, *right)
        }
        Expr::Pipeline { value, target, .. } => {
            expr_contains_transfer(ast, *value) || expr_contains_transfer(ast, *target)
        }
        Expr::Member { base, member, .. } => {
            expr_contains_transfer(ast, *base)
                || matches!(member, lang_syntax::syntax::Member::Computed(e) if expr_contains_transfer(ast, *e))
        }
        Expr::Index { base, index, .. } => {
            expr_contains_transfer(ast, *base) || expr_contains_transfer(ast, *index)
        }
        Expr::Range { start, end, .. } => {
            start.is_some_and(|e| expr_contains_transfer(ast, e))
                || end.is_some_and(|e| expr_contains_transfer(ast, e))
        }
        Expr::Call { callee, args } => {
            expr_contains_transfer(ast, *callee)
                || args.iter().any(|a| expr_contains_transfer(ast, a.value))
        }
        Expr::Wrap { args, .. } => args.iter().any(|a| expr_contains_transfer(ast, a.value)),
        Expr::DynamicMember { member, args, .. } => {
            expr_contains_transfer(ast, *member)
                || args
                    .iter()
                    .flatten()
                    .any(|a| expr_contains_transfer(ast, a.value))
        }
        Expr::Record { fields, spread, .. } => {
            fields
                .iter()
                .any(|f| f.value.is_some_and(|e| expr_contains_transfer(ast, e)))
                || spread.is_some_and(|e| expr_contains_transfer(ast, e))
        }
        Expr::MappedRecord {
            iterable, value, ..
        }
        | Expr::MappedTuple {
            iterable, value, ..
        } => expr_contains_transfer(ast, *iterable) || expr_contains_transfer(ast, *value),
        Expr::Array(items) | Expr::Tuple(items) => {
            items.iter().any(|&e| expr_contains_transfer(ast, e))
        }
        Expr::ArrayComp { source, body, .. } | Expr::RecurIn { source, body, .. } => {
            expr_contains_transfer(ast, *source) || expr_contains_transfer(ast, *body)
        }
        Expr::MapComp {
            source, key, value, ..
        } => {
            expr_contains_transfer(ast, *source)
                || expr_contains_transfer(ast, *key)
                || expr_contains_transfer(ast, *value)
        }
        Expr::Map(entries) => entries
            .iter()
            .any(|&(k, v)| expr_contains_transfer(ast, k) || expr_contains_transfer(ast, v)),
        Expr::If {
            condition, yes, no, ..
        } => {
            condition_contains_transfer(ast, condition)
                || expr_contains_transfer(ast, *yes)
                || no.is_some_and(|e| expr_contains_transfer(ast, e))
        }
        Expr::RecurLoop {
            inits, body, exit, ..
        } => {
            inits.iter().any(|i| expr_contains_transfer(ast, i.value))
                || expr_contains_transfer(ast, *body)
                || exit.is_some_and(|e| expr_contains_transfer(ast, e))
        }
        Expr::RecurJump { args } => args.iter().any(|a| expr_contains_transfer(ast, a.value)),
        Expr::Match { value, arms, .. } => {
            expr_contains_transfer(ast, *value)
                || arms.iter().any(|arm| {
                    arm.guard
                        .as_ref()
                        .is_some_and(|g| condition_contains_transfer(ast, g))
                        || expr_contains_transfer(ast, arm.body)
                })
        }
        Expr::GuardMatch { arms, .. } => arms.iter().any(|arm| match arm {
            lang_syntax::syntax::GuardArm::Wildcard(b) => expr_contains_transfer(ast, *b),
            lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                condition_contains_transfer(ast, condition) || expr_contains_transfer(ast, *body)
            }
        }),
        Expr::In { value, target, .. } => {
            expr_contains_transfer(ast, *value)
                || match target {
                    lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                        start.is_some_and(|e| expr_contains_transfer(ast, e))
                            || end.is_some_and(|e| expr_contains_transfer(ast, e))
                    }
                    lang_syntax::syntax::InTarget::Expr(e) => expr_contains_transfer(ast, *e),
                }
        }
    }
}

pub(super) fn display_def_name(hir: &Program, id: DefinitionId) -> String {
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
