use std::collections::{BTreeMap, BTreeSet};

use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{Condition, Expr, ExprId, Mode, Pattern, StmtKind, StringPart};
use lang_ty::Ty;

use super::stmt::{expr_contains_transfer, peel_trailing_record_expr};
use crate::behavior::{
    BKind, ClosureMeta, Collector, DirectBehaviorSite, FactoryFieldTarget, ForbidCheck,
    ForbidTarget, KnownFieldTarget, Owner, RuleOrigin, WalkCtx, WitnessCause,
};

impl<'a> Collector<'a> {
    pub(in crate::behavior) fn walk_expr(
        &mut self,
        ctx: &mut WalkCtx,
        expr_id: ExprId,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        let node = self.ast(ctx.file).expr(expr_id);
        let span = node.span;
        // Fresh composites and joins check each supplied expression against
        // its contextual type. Existing values must already carry every nested
        // promise, including the callable inside an escaped continuation.
        if let Some(expected) = self.program.callable_expectations.get(&span) {
            self.check_callable_coercion(ctx, expr_id, expected, "expected callable type");
            if !matches!(
                &node.value,
                Expr::Block { .. }
                    | Expr::If { .. }
                    | Expr::Match { .. }
                    | Expr::GuardMatch { .. }
                    | Expr::Record { .. }
                    | Expr::Array(_)
                    | Expr::Tuple(_)
                    | Expr::Map(_)
                    | Expr::Wrap { .. }
                    | Expr::Closure { .. }
            ) && let Some(actual) = self.program.types.get(&span)
            {
                self.check_nested_contract(span, Some(expr_id), actual, expected);
            }
        }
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
            | Expr::Accessor(_)
            | Expr::Macro(_)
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
                self.latent.block(span, expr_id);
            }
            Expr::Derive { base, body, .. } => {
                self.walk_expr(ctx, *base, all_fns);
                self.walk_expr(ctx, *body, all_fns);
                ctx.may_produce_stack_composite = true;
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
                        "`derive` on non-flat or >512B composite allocates on the GC heap",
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
                                fields.iter().filter_map(|f| f.explicit_value()).collect();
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
                // The call walker visits the left operand as argument zero
                // in the callee's context. A separate walk would materialize
                // a captured join literal before its scheduling boundary.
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
                // Direct field projection `buf[i].x` / `buf[i]._.ax` / `buf[i].(k)` on
                // `Sys::Buffer<FlatRecord>` reads only the single field word without allocating
                // an intermediate record. Reject tuple integer computed indices (`buf[i].(0)`).
                let mut direct_sys_buf_field = false;
                let is_static_record_member = match member {
                    lang_syntax::syntax::Member::Name(_) => true,
                    lang_syntax::syntax::Member::Computed(idx) => !matches!(
                        self.program
                            .types
                            .get(&self.ast(ctx.file).expr(*idx).span)
                            .map(Ty::erased_base),
                        Some(Ty::Int)
                    ),
                    lang_syntax::syntax::Member::Index(_) => false,
                };
                if !*safe && is_static_record_member {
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
                let base_ty = self
                    .program
                    .types
                    .get(&self.ast(ctx.file).expr(*base).span)
                    .map(Ty::erased_base);
                let is_sys_buf = base_ty.as_ref().is_some_and(|bt| {
                    matches!(
                        bt,
                        Ty::Adt(adt) if self.program.hir.is_sys_buffer(adt.definition)
                    )
                });
                let is_inline_safe = is_sys_buf || matches!(base_ty, Some(Ty::Array(_)));
                if is_slice {
                    self.seed_gc(
                        ctx,
                        span,
                        WitnessCause::GcAlloc,
                        "slicing allocates a new GC array/str/bytes copy",
                    );
                } else if *safe {
                    ctx.may_produce_stack_composite = true;
                    if !is_inline_safe {
                        self.seed_gc(
                            ctx,
                            span,
                            WitnessCause::GcAlloc,
                            "safe index on map/dynamic collection allocates Option on the GC heap",
                        );
                    } else if let Some(t) = self.program.types.get(&span)
                        && self.program.flat_sret_bytes(t).is_none()
                    {
                        match self.program.is_flat_nogc_layout(t) {
                            Some(true) => self.seed_gc_alloc(
                                ctx,
                                span,
                                WitnessCause::GcAlloc,
                                "safe index Option exceeds 512-byte stack sret limit outside Sys::Arena",
                            ),
                            Some(false) => self.seed_gc(
                                ctx,
                                span,
                                WitnessCause::GcAlloc,
                                "safe index result allocates a non-flat Option on the GC heap",
                            ),
                            None => {}
                        }
                    }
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
                    ctx.may_produce_stack_composite = true;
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
                self.check_job_initializers(
                    ctx,
                    fields
                        .iter()
                        .map(|field| field.expression)
                        .chain(spread.iter().copied()),
                );
                for field in fields {
                    if let Some(v) = field.explicit_value() {
                        self.walk_expr(ctx, v, all_fns);
                    } else {
                        self.check_field_shorthand(ctx, field.name.span);
                    }
                }
                if let Some(spread_id) = spread {
                    self.walk_expr(ctx, *spread_id, all_fns);
                    self.check_record_spread(ctx, span, *spread_id, fields);
                }
                ctx.may_produce_stack_composite = true;
                let ty = self.program.types.get(&span);
                if ty.and_then(|t| self.program.flat_sret_bytes(t)).is_some()
                    || self.expr_flat_sret_bytes(ctx.file, expr_id).is_some()
                    || (spread.is_none()
                        && (ty.is_some_and(|t| self.is_readonly_closure_record_ty(t, 0))
                            || self.is_readonly_closure_record_expr(ctx.file, expr_id, 0)))
                {
                    // Zero-GC flat stack/`sret` record (`<= 512` bytes) or read-only defunctionalized closure record.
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
                self.check_job_initializers(ctx, items.iter().copied());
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
                        .and_then(|et| self.program.is_flat_arena_layout(et))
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
                self.check_job_initializers(ctx, items.iter().copied());
                for &item in items {
                    self.walk_expr(ctx, item, all_fns);
                }
                if !items.is_empty() {
                    ctx.may_produce_stack_composite = true;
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
            Expr::Per {
                is_meta,
                source,
                state,
                spec,
                body,
                exit,
                ..
            } => {
                if *is_meta {
                    if self
                        .program
                        .staging
                        .concrete_mapped
                        .get(&span)
                        .is_some_and(Vec::is_empty)
                    {
                        return;
                    }
                    self.walk_expr(ctx, *body, all_fns);
                    return;
                }
                self.walk_expr(ctx, *source, all_fns);
                if let Some(st) = state {
                    self.walk_expr(ctx, st.value, all_fns);
                }
                self.walk_block(ctx, &[], &spec.helpers, span, all_fns);
                self.walk_expr(ctx, *body, all_fns);
                if let Some(exit) = exit {
                    self.walk_expr(ctx, *exit, all_fns);
                }
            }
            Expr::Loop {
                allow_diverge,
                inits,
                spec,
                body,
                exit,
            } => {
                for init in inits {
                    self.latent
                        .bind(self.program, ctx.file, init.pattern, init.value);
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
                            "explicit `loop @diverge` loop".into()
                        } else {
                            "unproved `loop`".into()
                        }),
                        explicit: *allow_diverge,
                    });
                }
                self.walk_block(ctx, &[], &spec.helpers, span, all_fns);
                self.latent.enter_loop(inits);
                self.walk_expr(ctx, *body, all_fns);
                self.latent.exit_loop();
                if let Some(exit) = exit {
                    self.walk_expr(ctx, *exit, all_fns);
                }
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
                                Ty::Array(m) => self.program.is_flat_arena_layout(&m.ty),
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
                self.latent.recur(self.program, ctx.file, args);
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
                    && let Some((_, _, body)) = arm.as_case()
                {
                    self.walk_expr(ctx, body, all_fns);
                    return;
                }
                self.walk_expr(ctx, *value, all_fns);
                for arm in arms {
                    arm.for_each_case(&mut |pattern, _, _| {
                        self.latent.bind(self.program, ctx.file, pattern, *value);
                    });
                }
                self.walk_match_arms(ctx, arms, all_fns);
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
            Expr::Transfer { kind, value } => {
                if let Some(v) = value {
                    if *kind == lang_syntax::syntax::Transfer::Return {
                        self.latent.result(ctx.owner, ctx.file, *v);
                    }
                    self.walk_expr(ctx, *v, all_fns);
                    if let Some(fn_id) = ctx.enclosing_fn
                        && let Some(call) = self.program.callables.get(&fn_id)
                    {
                        let ret_ty = call.result.clone();
                        self.check_callable_coercion(ctx, *v, &ret_ty, "return type");
                    }
                }
            }
            Expr::TailJump { target, args } => {
                self.walk_tail_jump(ctx, span, target, args, all_fns);
            }
            Expr::DynamicMember { member, args, .. } => {
                self.walk_expr(ctx, *member, all_fns);
                if let Some(args) = args
                    && let Some(target) = self.program.staging.concrete_dynamic_targets.get(&span)
                    && matches!(
                        self.program.hir.definition(*target).kind,
                        DefinitionKind::Function | DefinitionKind::Primitive(_)
                    )
                {
                    let arguments: Vec<_> = args.iter().map(|a| a.value).collect();
                    self.walk_call_like(ctx, span, expr_id, &arguments, all_fns);
                } else {
                    for arg in args.iter().flatten() {
                        self.walk_expr(ctx, arg.value, all_fns);
                    }
                    if let Some(args) = args {
                        for target in self.program.pending_function_targets(span) {
                            let actuals: Vec<_> = args.iter().map(|a| a.value).collect();
                            self.link_named_function_call(ctx, span, target, &actuals, false);
                        }
                    }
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
                ctx.may_produce_stack_composite = true;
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

    fn walk_match_arms(
        &mut self,
        ctx: &mut WalkCtx,
        arms: &[lang_syntax::syntax::MatchArm],
        all_fns: &mut Vec<DefinitionId>,
    ) {
        use lang_syntax::syntax::MatchArm;
        for arm in arms {
            match arm {
                MatchArm::Case {
                    pattern,
                    guard,
                    body,
                } => {
                    self.walk_pattern_exprs(ctx, *pattern, all_fns);
                    if let Some(guard) = guard {
                        self.walk_condition(ctx, guard, all_fns);
                    }
                    self.walk_expr(ctx, *body, all_fns);
                }
                MatchArm::Expansion(lang_syntax::syntax::TemplateExpansion::Each {
                    items: arms,
                    span,
                    ..
                }) => {
                    if self
                        .program
                        .staging
                        .concrete_mapped
                        .get(span)
                        .is_some_and(Vec::is_empty)
                    {
                        continue;
                    }
                    self.walk_match_arms(ctx, arms, all_fns);
                }
                MatchArm::Expansion(lang_syntax::syntax::TemplateExpansion::Select {
                    yes,
                    no,
                    span,
                    ..
                }) => match self.program.staging.meta_if_decisions.get(span).copied() {
                    Some(true) => self.walk_match_arms(ctx, yes, all_fns),
                    Some(false) => self.walk_match_arms(ctx, no, all_fns),
                    None => {
                        self.walk_match_arms(ctx, yes, all_fns);
                        self.walk_match_arms(ctx, no, all_fns);
                    }
                },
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
            Pattern::Literal(lit) if lit.kind == lang_syntax::syntax::LiteralKind::Int => {
                if !Self::int_literal_fits_small_int(&lit.text) {
                    self.seed_gc(
                        ctx,
                        ast.pattern(pat).span,
                        WitnessCause::BigIntOverflow,
                        "integer literal pattern outside 62-bit SmallInt range requires BigInt equality",
                    );
                }
            }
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
            Pattern::DynamicConstructor { tag, payload, .. } => {
                let tag = *tag;
                let payload = *payload;
                self.walk_expr(ctx, tag, all_fns);
                if let Some(p) = payload {
                    self.walk_pattern_exprs(ctx, p, all_fns);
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
            Pattern::Macro(_)
            | Pattern::Wildcard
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
                    self.latent.bind(self.program, ctx.file, *pattern, *e);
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

    pub(in crate::behavior) fn factory_record_fields(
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
            if let Some(mut val) = field.explicit_value() {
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
                            && self.program.hir.operation_effect(target_id).is_none()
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
                && self.program.hir.operation_effect(target_id).is_none()
            {
                map.insert(field.name.value.clone(), FactoryFieldTarget::Fn(target_id));
            }
        }
        map
    }

    fn check_record_spread(
        &mut self,
        ctx: &WalkCtx,
        span: Span,
        source: ExprId,
        fields: &[lang_syntax::syntax::ValueField],
    ) {
        let source_span = self.ast(ctx.file).expr(source).span;
        let Some(Ty::Record(expected, _)) = self.program.types.get(&span).map(Ty::base_ty) else {
            return;
        };
        let Some(source_ty) = self.program.types.get(&source_span) else {
            return;
        };
        let layout;
        let actual = if let Ty::Adt(adt) = source_ty.base_ty() {
            layout = self.program.nominal_layout(adt);
            layout.as_ref().unwrap_or(source_ty)
        } else {
            source_ty
        };
        let Ty::Record(stored, _) = actual.base_ty() else {
            return;
        };
        let inherited = expected
            .iter()
            .filter(|(name, ty)| {
                !fields.iter().any(|f| f.name.value == **name)
                    && stored.get(*name).is_some_and(|member| member.ty != ty.ty)
            })
            .map(|(name, member)| (name.clone(), member.clone()))
            .collect::<BTreeMap<_, _>>();
        if !inherited.is_empty() {
            self.check_nested_contract(source_span, None, actual, &Ty::Record(inherited, true));
        }
    }

    pub(super) fn resolve_record_expr_fields(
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
                if self.imports.behaviors.contains_key(&fn_id) {
                    return None;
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

    pub(in crate::behavior) fn is_non_var_record_field(
        &self,
        binding_id: DefinitionId,
        field: &str,
    ) -> bool {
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
                ops.insert(
                    if c.is_direct_open() {
                        "@.. @no(ctl)"
                    } else {
                        "@.."
                    }
                    .into(),
                );
            }
        }
        ops.into_iter().collect()
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::behavior) fn walk_closure_expr(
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
                self.forbid_checks.push(ForbidCheck {
                    span: bspan,
                    behavior,
                    target: ForbidTarget::Owner(closure_owner),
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
            local_callables: ctx.local_callables.clone(),
            local_record_fields: ctx.local_record_fields.clone(),
            non_zero_locals: BTreeSet::new(),
            active_post_defers: Vec::new(),
            handlers: Vec::new(),
            may_produce_stack_composite: false,
            user_file: ctx.user_file,
        };
        self.latent
            .parameters(closure_owner, &closure_ctx.formal_indices);
        self.latent.result(closure_owner, ctx.file, body);
        self.walk_expr(&mut closure_ctx, body, all_fns);
        if arena_depth == 0
            && closure_ctx.may_produce_stack_composite
            && let Some(Ty::Callable(call)) = self.program.types.get(&span)
            && matches!(call.result_mode, Mode::Plain | Mode::New)
            && self.is_non_flat_gc_composite_return(&call.result)
        {
            self.seed(
                closure_owner,
                BKind::Gc,
                RuleOrigin {
                    at: Some(span),
                    call: None,
                    cause: Some(WitnessCause::GcAlloc),
                    detail: Some(
                        "returning non-flat composite type requires GC heap (cannot use stack sret; refine int fields e.g. I32/U32)".into(),
                    ),
                    follow_premise: None,
                },
            );
        }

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
}
