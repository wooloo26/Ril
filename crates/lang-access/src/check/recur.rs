use super::*;

struct IterInitInfo {
    pattern: lang_syntax::syntax::PatternId,
    mode: Mode,
    source_datum: Datum,
    elem_datum: Datum,
    source_results: BTreeSet<ResultOccurrence>,
    elem_ty: Ty,
}

struct RecurLoopSpec<'a> {
    state_inits: &'a [&'a lang_syntax::syntax::LoopInit],
    slot_infos: &'a [RecurSlotAccess],
    iter_inits: &'a [IterInitInfo],
    prior_holds: usize,
    body: ExprId,
    exit: Option<ExprId>,
    span: Span,
}

impl Analyzer<'_> {
    fn detect_recur_collection_traversal(
        &self,
        ctx: &Context,
        ledger: &Ledger,
        inits: &[lang_syntax::syntax::LoopInit],
        body: ExprId,
        span: Span,
    ) -> Option<(RecurCollectionTraversal, Datum)> {
        let ast = self.ast(ctx.file);
        let varying_outer = self.program.proofs.recur_varying_outer.get(&span);

        // Optional `if lo < hi` guard in a two-endpoint `recur 0..len(xs) as i..end` loop.
        let two_end_guard = (|| -> Option<(Span, Span, Span)> {
            let Expr::Block { statements, .. } = &ast.expr(body).value else {
                return None;
            };
            let [only_stmt] = statements.as_slice() else {
                return None;
            };
            let StmtKind::Expr(if_expr_id) = ast.stmt(*only_stmt).value.kind else {
                return None;
            };
            let guard_if_span = ast.expr(if_expr_id).span;
            let Expr::If { condition, .. } = &ast.expr(if_expr_id).value else {
                return None;
            };
            let cond_id = condition.as_single_expr()?;
            let (cond_lo, cond_hi) = match &ast.expr(cond_id).value {
                Expr::Binary { left, op, right } => match op.value.as_str() {
                    "<" => (*left, *right),
                    ">" => (*right, *left),
                    _ => return None,
                },
                Expr::In {
                    value,
                    target:
                        lang_syntax::syntax::InTarget::Range {
                            start,
                            end: Some(hi_expr),
                            inclusive: false,
                            ..
                        },
                    ..
                } => {
                    let lo_ok = match start {
                        None => true,
                        Some(lo_e) => matches!(
                            &ast.expr(*lo_e).value,
                            Expr::Literal(lit) if lit.kind == LiteralKind::Int && lit.text == "0"
                        ),
                    };
                    if !lo_ok {
                        return None;
                    }
                    (*value, *hi_expr)
                }
                _ => return None,
            };
            let Expr::Path(cond_lo_path) = &ast.expr(cond_lo).value else {
                return None;
            };
            let Expr::Path(cond_hi_path) = &ast.expr(cond_hi).value else {
                return None;
            };
            Some((
                guard_if_span,
                self.declaration(cond_lo_path.span)?,
                self.declaration(cond_hi_path.span)?,
            ))
        })();

        for (slot_index, init) in inits.iter().enumerate() {
            let Expr::Range {
                start: Some(start_id),
                end: Some(end_id),
                inclusive: false,
            } = ast.expr(init.value).value
            else {
                continue;
            };
            let Expr::Literal(start_lit) = &ast.expr(start_id).value else {
                continue;
            };
            if start_lit.kind != LiteralKind::Int || start_lit.text != "0" {
                continue;
            }
            let Expr::Call { callee, args } = &ast.expr(end_id).value else {
                continue;
            };
            let Expr::Path(callee_path) = &ast.expr(*callee).value else {
                continue;
            };
            let Some(callee_def) = self.definition(callee_path.span) else {
                continue;
            };
            if self.program.hir.intrinsic(callee_def) != Some(lang_hir::Intrinsic::Len) {
                continue;
            }
            let [len_arg] = args.as_slice() else {
                continue;
            };
            let Expr::Path(coll_path) = &ast.expr(len_arg.value).value else {
                continue;
            };
            let Some(coll_decl) = self.declaration(coll_path.span) else {
                continue;
            };
            // Soundness: cannot discharge E0720 if `coll` is mutated/resized inside the loop.
            if varying_outer.is_some_and(|set| set.contains(&coll_decl)) {
                continue;
            }
            let pat = match &ast.pattern(init.pattern).value {
                Pattern::Typed { pattern, .. } => &ast.pattern(*pattern).value,
                other => other,
            };
            let (single_cursor, lo_decl, lo_name, hi_decl, guard_if_span) = match pat {
                Pattern::Binding(_, name) => (true, name.span, name.value.clone(), None, None),
                Pattern::RangeBind {
                    lo: lo_name,
                    hi: hi_name,
                    inclusive: false,
                } => {
                    let guard_span = two_end_guard
                        .filter(|&(_, cond_lo_decl, cond_hi_decl)| {
                            lo_name.span == cond_lo_decl && hi_name.span == cond_hi_decl
                        })
                        .map(|(s, _, _)| s);
                    (
                        false,
                        lo_name.span,
                        lo_name.value.clone(),
                        Some(hi_name.span),
                        guard_span,
                    )
                }
                _ => continue,
            };
            let Some(coll_slot) = ledger.slots.get(&coll_decl) else {
                continue;
            };
            let collections = coll_slot.value.collection_results();
            let all_pending: BTreeSet<ResultOccurrence> = coll_slot
                .value
                .results()
                .into_iter()
                .filter(|item| ledger.result_pending(item))
                .collect();
            if all_pending.is_empty() {
                continue;
            }
            let covered = if !collections.is_empty() {
                coll_slot
                    .value
                    .guaranteed_collection_result(&ledger.choices)
                    .into_iter()
                    .collect()
            } else {
                all_pending.iter().cloned().collect()
            };
            let sample_targets = if !collections.is_empty() {
                collections
            } else {
                all_pending
            };
            return Some((
                RecurCollectionTraversal {
                    slot_index,
                    single_cursor,
                    coll_decl,
                    lo_decl,
                    hi_decl,
                    lo_name,
                    guard_if_span,
                    covered,
                    collections: sample_targets,
                },
                coll_slot.value.clone(),
            ));
        }
        None
    }

    fn try_unroll_const_recur(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        inits: &[lang_syntax::syntax::LoopInit],
        body: ExprId,
        exit: Option<ExprId>,
        span: Span,
    ) -> Option<Datum> {
        if exit.is_some() {
            return None;
        }
        let ast = self.ast(ctx.file);
        let [init] = inits else {
            return None;
        };
        let Expr::Range {
            start: Some(start_id),
            end: Some(end_id),
            inclusive,
        } = ast.expr(init.value).value
        else {
            return None;
        };
        let Expr::Literal(start_lit) = &ast.expr(start_id).value else {
            return None;
        };
        let Expr::Literal(end_lit) = &ast.expr(end_id).value else {
            return None;
        };
        if start_lit.kind != LiteralKind::Int || end_lit.kind != LiteralKind::Int {
            return None;
        }
        let start_val: i64 = start_lit.text.replace('_', "").parse().ok()?;
        let end_val: i64 = end_lit.text.replace('_', "").parse().ok()?;
        let count_i64 = end_val - start_val + i64::from(inclusive);
        if !(0..=8).contains(&count_i64) {
            return None;
        }
        let count = count_i64 as usize;

        let pat = match &ast.pattern(init.pattern).value {
            Pattern::Typed { pattern, .. } => &ast.pattern(*pattern).value,
            other => other,
        };
        let (single_cursor, lo_decl, lo_name, hi_decl, body_block_id) = match pat {
            Pattern::Binding(_, name) => (true, name.span, name.value.clone(), None, body),
            Pattern::RangeBind {
                lo: lo_name,
                hi: hi_name,
                inclusive: pat_inc,
            } => {
                if *pat_inc != inclusive {
                    return None;
                }
                // Bounded dual-endpoint `loop` is auto-guarded, so the body is directly
                // guarded by `lo < hi` / `lo <= hi`. Also peel an optional redundant `if lo < hi`
                // wrapper if present.
                let inner_body = (|| -> Option<ExprId> {
                    let Expr::Block { statements, .. } = &ast.expr(body).value else {
                        return None;
                    };
                    let [only_stmt] = statements.as_slice() else {
                        return None;
                    };
                    let StmtKind::Expr(if_id) = ast.stmt(*only_stmt).value.kind else {
                        return None;
                    };
                    let Expr::If {
                        condition,
                        yes,
                        no: None,
                        ..
                    } = &ast.expr(if_id).value
                    else {
                        return None;
                    };
                    let cond_id = condition.as_single_expr()?;
                    let (cond_lo, cond_hi) = match &ast.expr(cond_id).value {
                        Expr::Binary { left, op, right } => {
                            let expected_op = if inclusive { "<=" } else { "<" };
                            if op.value != expected_op {
                                return None;
                            }
                            (*left, *right)
                        }
                        Expr::In {
                            value,
                            target:
                                lang_syntax::syntax::InTarget::Range {
                                    start,
                                    end: Some(hi_expr),
                                    inclusive: in_inc,
                                    ..
                                },
                            ..
                        } => {
                            if *in_inc != inclusive {
                                return None;
                            }
                            let lo_ok = match start {
                                None => true,
                                Some(lo_e) => match &ast.expr(*lo_e).value {
                                    Expr::Literal(lit) if lit.kind == LiteralKind::Int => lit
                                        .text
                                        .replace('_', "")
                                        .parse::<i64>()
                                        .is_ok_and(|v| v <= start_val),
                                    _ => false,
                                },
                            };
                            if !lo_ok {
                                return None;
                            }
                            (*value, *hi_expr)
                        }
                        _ => return None,
                    };
                    let Expr::Path(lp) = &ast.expr(cond_lo).value else {
                        return None;
                    };
                    let Expr::Path(rp) = &ast.expr(cond_hi).value else {
                        return None;
                    };
                    if self.declaration(lp.span) != Some(lo_name.span)
                        || self.declaration(rp.span) != Some(hi_name.span)
                    {
                        return None;
                    }
                    Some(*yes)
                })()
                .unwrap_or(body);
                (
                    false,
                    lo_name.span,
                    lo_name.value.clone(),
                    Some(hi_name.span),
                    inner_body,
                )
            }
            _ => return None,
        };

        let Expr::Block {
            statements: yes_stmts,
            helpers: yes_helpers,
        } = &ast.expr(body_block_id).value
        else {
            return None;
        };
        if !yes_helpers.is_empty() {
            return None;
        }
        let (&last_stmt, prefix_stmts) = yes_stmts.split_last()?;
        let StmtKind::Expr(jump_id) = ast.stmt(last_stmt).value.kind else {
            return None;
        };
        let Expr::RecurJump { args } = &ast.expr(jump_id).value else {
            return None;
        };
        let [jump_arg] = args.as_slice() else {
            return None;
        };
        let is_lo_plus_one = |e_id: ExprId| match &ast.expr(e_id).value {
            Expr::Binary { left, op, right } if op.value == "+" => {
                let is_lo = |e: ExprId| {
                    matches!(
                        &ast.expr(e).value,
                        Expr::Path(p) if self.declaration(p.span) == Some(lo_decl)
                    )
                };
                let is_one = |e: ExprId| {
                    matches!(
                        &ast.expr(e).value,
                        Expr::Literal(lit) if lit.kind == LiteralKind::Int && lit.text == "1"
                    )
                };
                (is_lo(*left) && is_one(*right)) || (is_one(*left) && is_lo(*right))
            }
            _ => false,
        };
        let valid_jump = if let Some(name) = &jump_arg.name {
            name.value == lo_name && is_lo_plus_one(jump_arg.value)
        } else if single_cursor {
            is_lo_plus_one(jump_arg.value)
        } else if let Expr::Range {
            start: Some(next_s),
            end: Some(next_e),
            inclusive: jump_inc,
        } = ast.expr(jump_arg.value).value
        {
            let same_hi = matches!(
                &ast.expr(next_e).value,
                Expr::Path(p) if hi_decl.is_some() && self.declaration(p.span) == hi_decl
            );
            jump_inc == inclusive && same_hi && is_lo_plus_one(next_s)
        } else {
            false
        };
        if !valid_jump {
            return None;
        }
        fn expr_has_transfer_or_recur(ast: &Ast, id: ExprId) -> bool {
            match &ast.expr(id).value {
                Expr::RecurJump { .. }
                | Expr::Transfer { .. }
                | Expr::TailJump { .. }
                | Expr::Per { .. }
                | Expr::Loop { .. } => true,
                Expr::Block { statements, .. } => statements
                    .iter()
                    .any(|&s| stmt_has_transfer_or_recur(ast, s)),
                Expr::If {
                    condition, yes, no, ..
                } => {
                    let cond_has = condition.items.iter().any(|item| match item {
                        lang_syntax::syntax::ConditionItem::Expr(e)
                        | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                            expr_has_transfer_or_recur(ast, *e)
                        }
                    });
                    cond_has
                        || expr_has_transfer_or_recur(ast, *yes)
                        || no.is_some_and(|e| expr_has_transfer_or_recur(ast, e))
                }
                Expr::Match { value, arms, .. } => {
                    expr_has_transfer_or_recur(ast, *value)
                        || arms
                            .iter()
                            .any(|arm| arm.any_expr(&mut |e| expr_has_transfer_or_recur(ast, e)))
                }
                Expr::GuardMatch { .. } => true,
                Expr::Call { callee, args } => {
                    expr_has_transfer_or_recur(ast, *callee)
                        || args
                            .iter()
                            .any(|a| expr_has_transfer_or_recur(ast, a.value))
                }
                Expr::Wrap { args, .. } => args
                    .iter()
                    .any(|a| expr_has_transfer_or_recur(ast, a.value)),
                Expr::Pipeline { value, target, .. } => {
                    expr_has_transfer_or_recur(ast, *value)
                        || expr_has_transfer_or_recur(ast, *target)
                }
                Expr::Binary { left, right, .. } => {
                    expr_has_transfer_or_recur(ast, *left)
                        || expr_has_transfer_or_recur(ast, *right)
                }
                Expr::Unary { value, .. }
                | Expr::Cast { value, .. }
                | Expr::Raw { base: value, .. }
                | Expr::Meta(value) => expr_has_transfer_or_recur(ast, *value),
                Expr::Member { base, member, .. } => {
                    expr_has_transfer_or_recur(ast, *base)
                        || matches!(
                            member,
                            lang_syntax::syntax::Member::Computed(e)
                                if expr_has_transfer_or_recur(ast, *e)
                        )
                }
                Expr::Index { base, index, .. } => {
                    expr_has_transfer_or_recur(ast, *base)
                        || expr_has_transfer_or_recur(ast, *index)
                }
                Expr::Derive { base, body, .. } => {
                    expr_has_transfer_or_recur(ast, *base) || expr_has_transfer_or_recur(ast, *body)
                }
                Expr::In { value, target, .. } => {
                    expr_has_transfer_or_recur(ast, *value)
                        || match target {
                            lang_syntax::syntax::InTarget::Expr(e) => {
                                expr_has_transfer_or_recur(ast, *e)
                            }
                            lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                                start.is_some_and(|e| expr_has_transfer_or_recur(ast, e))
                                    || end.is_some_and(|e| expr_has_transfer_or_recur(ast, e))
                            }
                        }
                }
                Expr::Range { start, end, .. } => {
                    start.is_some_and(|e| expr_has_transfer_or_recur(ast, e))
                        || end.is_some_and(|e| expr_has_transfer_or_recur(ast, e))
                }
                Expr::Record { fields, spread, .. } => {
                    fields.iter().any(|f| {
                        f.explicit_value()
                            .is_some_and(|v| expr_has_transfer_or_recur(ast, v))
                    }) || spread.is_some_and(|s| expr_has_transfer_or_recur(ast, s))
                }
                Expr::MappedRecord { value, .. } | Expr::MappedTuple { value, .. } => {
                    expr_has_transfer_or_recur(ast, *value)
                }
                Expr::DynamicMember { args, .. } => args
                    .iter()
                    .flatten()
                    .any(|a| expr_has_transfer_or_recur(ast, a.value)),
                Expr::Array(items) | Expr::Tuple(items) => {
                    items.iter().any(|&e| expr_has_transfer_or_recur(ast, e))
                }
                Expr::ArrayComp { source, body, .. } => {
                    expr_has_transfer_or_recur(ast, *source)
                        || expr_has_transfer_or_recur(ast, *body)
                }
                Expr::MapComp {
                    source, key, value, ..
                } => {
                    expr_has_transfer_or_recur(ast, *source)
                        || expr_has_transfer_or_recur(ast, *key)
                        || expr_has_transfer_or_recur(ast, *value)
                }
                Expr::Map(entries) => entries.iter().any(|&(k, v)| {
                    expr_has_transfer_or_recur(ast, k) || expr_has_transfer_or_recur(ast, v)
                }),
                Expr::Interpolated(parts) => parts.iter().any(|part| match part {
                    lang_syntax::syntax::StringPart::Interpolation(e) => {
                        expr_has_transfer_or_recur(ast, *e)
                    }
                    lang_syntax::syntax::StringPart::Text(_) => false,
                }),
                Expr::Closure { .. }
                | Expr::Path(_)
                | Expr::Unit
                | Expr::Literal(_)
                | Expr::Quote(_)
                | Expr::Accessor(_)
                | Expr::Macro(_)
                | Expr::Hole => false,
            }
        }
        fn stmt_has_transfer_or_recur(ast: &Ast, id: StmtId) -> bool {
            match &ast.stmt(id).value.kind {
                StmtKind::Defer { .. } => true,
                StmtKind::Expr(e) => expr_has_transfer_or_recur(ast, *e),
                StmtKind::With(handlers) => handlers
                    .iter()
                    .any(|h| expr_has_transfer_or_recur(ast, h.value)),
                StmtKind::WithCall { call, .. } => expr_has_transfer_or_recur(ast, *call),
                StmtKind::Binding(binding) => {
                    binding
                        .value
                        .is_some_and(|v| expr_has_transfer_or_recur(ast, v))
                        || binding
                            .fallback
                            .is_some_and(|f| expr_has_transfer_or_recur(ast, f))
                }
                StmtKind::Function(_)
                | StmtKind::Type(_)
                | StmtKind::Effect { .. }
                | StmtKind::EffectAlias { .. }
                | StmtKind::Sub { .. }
                | StmtKind::ForeignUse { .. }
                | StmtKind::ModuleForbids(_)
                | StmtKind::Import(_)
                | StmtKind::Macro(_)
                | StmtKind::Error => false,
            }
        }
        // Only unroll when prefix statements do not contain nested recur jumps or early transfers.
        for &stmt_id in prefix_stmts {
            if stmt_has_transfer_or_recur(ast, stmt_id) {
                return None;
            }
        }
        let entry = ledger.clone();
        let scope = ctx.scope;
        let program = self.program;
        let local_data = |s: Span| {
            s.file == scope.file
                && s.start >= scope.start
                && s.end <= scope.end
                && program.types.get(&s).is_some_and(|ty| {
                    !matches!(
                        ty,
                        Ty::Callable(_) | Ty::Unknown | Ty::Param(_) | Ty::Infer(_)
                    )
                })
        };
        let yes_span = ast.expr(body_block_id).span;
        for iter_idx in 0..count {
            let mut local = Box::new(ctx.clone());
            local.scope = yes_span;
            self.bind(
                &local,
                ledger,
                init.pattern,
                &Storage::default(),
                Datum::default(),
                BindingSite::Declaration,
            );
            for &stmt_id in prefix_stmts {
                self.statement(&mut local, ledger, stmt_id, false);
            }
            let start_ret = ctx.return_values.len();
            ctx.return_values
                .extend(local.return_values.into_iter().skip(start_ret));
            if !local.reachable || ledger.no_continuation {
                ledger.slots.retain(|id, _| entry.slots.contains_key(id));
                ledger.holds.truncate(entry.holds.len());
                ctx.reachable = false;
                break;
            }
            if iter_idx + 1 < count {
                ledger.loop_backedge_with_datums(
                    span,
                    yes_span,
                    &entry,
                    local_data,
                    false,
                    &mut [],
                );
            } else {
                ledger.slots.retain(|id, _| entry.slots.contains_key(id));
                ledger.holds.truncate(entry.holds.len());
            }
        }
        Some(Datum::default())
    }

    #[inline(never)]
    fn check_meta_per_access(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        pattern: lang_syntax::syntax::PatternId,
        body: ExprId,
        span: Span,
    ) -> Datum {
        if let Some(items) = self.program.staging.concrete_mapped.get(&span) {
            if items.is_empty() {
                return Datum::default();
            }
            if items.len() == 1 {
                let mut local_ledger = Box::new(ledger.clone());
                let prior: BTreeSet<_> = local_ledger.slots.keys().copied().collect();
                let plain = lang_syntax::syntax::Storage::default();
                self.bind(
                    ctx,
                    &mut local_ledger,
                    pattern,
                    &plain,
                    Datum::default(),
                    BindingSite::ScopedPattern,
                );
                let _ = self.expr(ctx, &mut local_ledger, body);
                local_ledger.slots.retain(|id, _| prior.contains(id));
                *ledger = *local_ledger;
                return Datum::default();
            }
        }
        let ast = self.ast(ctx.file);
        let body_span = ast.expr(body).span;
        let entry = Box::new(ledger.clone());
        let scope = ctx.scope;
        let program = self.program;
        let local_data = |s: Span| {
            s.file == scope.file
                && s.start >= scope.start
                && s.end <= scope.end
                && program.types.get(&s).is_some_and(|ty| {
                    !matches!(
                        ty,
                        Ty::Callable(_) | Ty::Unknown | Ty::Param(_) | Ty::Infer(_)
                    )
                })
        };
        let max_passes = 64 + entry.slots.len();
        let mut head = Box::new((*entry).clone());
        head.take_choice(span, 0);
        let mut last_body_exit: Option<Ledger> = None;
        for _ in 1..=max_passes {
            let mut inside = Box::new((*head).clone());
            let mut local = Box::new(ctx.clone());
            local.scope = body_span;
            self.bind(
                &local,
                &mut inside,
                pattern,
                &lang_syntax::syntax::Storage::default(),
                Datum::default(),
                BindingSite::ScopedPattern,
            );
            if local.reachable {
                let _ = self.expr(&mut local, &mut inside, body);
            }
            let ret_start = ctx.return_values.len();
            ctx.return_values
                .extend(local.return_values.drain(ret_start..));
            if local.reachable && !inside.no_continuation {
                last_body_exit = Some((*inside).clone());
                let mut backedge = *inside;
                let mut extra = [];
                backedge.loop_backedge_with_datums(
                    span, body_span, &entry, local_data, true, &mut extra,
                );
                backedge.take_choice(span, 1);
                let mut next_head = (*entry).clone();
                next_head.merge(&entry, &[(*head).clone(), backedge]);
                if next_head == *head {
                    break;
                }
                *head = next_head;
            } else {
                break;
            }
        }
        if let Some(mut exit_ledger) = last_body_exit {
            exit_ledger
                .slots
                .retain(|id, _| entry.slots.contains_key(id));
            ledger.merge(&entry, &[(*entry).clone(), exit_ledger]);
        }
        Datum::default()
    }

    fn prepare_loop_state_init(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        init: &lang_syntax::syntax::LoopInit,
    ) -> (Datum, RecurSlotAccess) {
        let ast = self.ast(ctx.file);
        let pat = match &ast.pattern(init.pattern).value {
            Pattern::Typed { pattern, .. } => &ast.pattern(*pattern).value,
            other => other,
        };
        if let Expr::Range {
            start: Some(s),
            end: Some(e),
            ..
        } = ast.expr(init.value).value
        {
            self.expr(ctx, ledger, s);
            self.expr(ctx, ledger, e);
            let (lo_name, hi_name, decl) = match pat {
                Pattern::Binding(_, name) => (Some(name.value.clone()), None, Some(name.span)),
                Pattern::RangeBind { lo, hi, .. } => (
                    Some(lo.value.clone()),
                    Some(hi.value.clone()),
                    Some(lo.span),
                ),
                _ => (None, None, None),
            };
            (
                Datum::default(),
                RecurSlotAccess {
                    is_range: true,
                    mode: Mode::Plain,
                    name: lo_name.clone(),
                    lo_name,
                    hi_name,
                    decl,
                    is_must_consume: false,
                },
            )
        } else {
            let mut val = self.expr(ctx, ledger, init.value);
            let val_span = ast.expr(init.value).span;
            let (slot_mode, slot_name, slot_decl) = match pat {
                Pattern::Binding(storage, name) => {
                    (storage.mode, Some(name.value.clone()), Some(name.span))
                }
                _ => (Mode::Plain, None, None),
            };
            let pat_ty = self.ty(ast.pattern(init.pattern).span);
            let is_must_consume = self.program.is_must_consume(pat_ty);
            if is_must_consume {
                self.consume_linear(ctx, ledger, &mut val);
            }
            match slot_mode {
                Mode::Plain => {
                    if !is_must_consume
                        && val.all_linear().is_empty()
                        && val
                            .roots
                            .iter()
                            .all(|r| r.new || r.mode == Access::Immutable)
                    {
                        val.freeze();
                    } else if !is_must_consume && val.writers() {
                        self.error(
                            Code::E0510,
                            val_span,
                            "plain loop state slot requires an immutable snapshot or new value",
                        );
                    }
                }
                Mode::Ref => {
                    val.receive_binding(Access::Ref);
                }
                Mode::Shared => {
                    if !val.roots.is_empty() && !val.writers() {
                        self.error(
                            Code::E0510,
                            val_span,
                            "^mut loop state slot requires writable authority",
                        );
                    }
                    if let Some(decl) = slot_decl
                        && val.writers()
                    {
                        self.require_shared_local(ctx, decl, &val);
                    }
                    val.receive_binding(Access::Shared);
                }
                Mode::Mut => {
                    let is_exclusive_new = val.requires_new || val.roots.iter().all(|r| r.new);
                    if !val.roots.is_empty() && !is_exclusive_new {
                        self.error(
                            Code::E0510,
                            val_span,
                            "mut loop state slot requires an exclusive new value",
                        );
                    }
                }
                Mode::Via | Mode::New => {}
            }
            (
                val,
                RecurSlotAccess {
                    is_range: false,
                    mode: slot_mode,
                    name: slot_name,
                    lo_name: None,
                    hi_name: None,
                    decl: slot_decl,
                    is_must_consume,
                },
            )
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_per_loop(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        (is_meta, source, mode, pattern): (bool, ExprId, Mode, lang_syntax::syntax::PatternId),
        state: Option<&lang_syntax::syntax::LoopInit>,
        body: ExprId,
        exit: Option<ExprId>,
        span: Span,
    ) -> Datum {
        if is_meta {
            return self.check_meta_per_access(ctx, ledger, pattern, body, span);
        }
        if !ctx.runtime
            && self
                .program
                .staging
                .concrete_mapped
                .get(&span)
                .is_some_and(Vec::is_empty)
        {
            let _ = self.expr(ctx, ledger, source);
            let mut acc_out = Datum::default();
            if let Some(st) = state {
                let (d, _) = self.prepare_loop_state_init(ctx, ledger, st);
                acc_out = d;
            }
            return if let Some(ex) = exit {
                self.expr(ctx, ledger, ex)
            } else {
                acc_out
            };
        }
        let ast = self.ast(ctx.file);
        let prior_holds = ledger.holds.len();
        let source_span = ast.expr(source).span;
        let (is_range, source_datum, elem_datum, source_results, elem_ty) =
            self.prepare_in_source(ctx, ledger, source, pattern);
        if !is_range && !source_datum.roots.is_empty() {
            ledger.holds.push((
                HoldKind::Iteration,
                Mode::Ref,
                source_datum.clone(),
                source_span,
            ));
        }
        let iter_inits = vec![IterInitInfo {
            pattern,
            mode,
            source_datum,
            elem_datum,
            source_results,
            elem_ty,
        }];
        let mut state_inits = Vec::new();
        let mut init_datums = Vec::new();
        let mut slot_infos = Vec::new();
        if let Some(st) = state {
            state_inits.push(st);
            let (d, info) = self.prepare_loop_state_init(ctx, ledger, st);
            init_datums.push(d);
            slot_infos.push(info);
        }
        let out = self.check_recur_loop_core(
            ctx,
            ledger,
            &RecurLoopSpec {
                state_inits: &state_inits,
                slot_infos: &slot_infos,
                iter_inits: &iter_inits,
                prior_holds,
                body,
                exit,
                span,
            },
            init_datums,
            None,
        );
        ledger.holds.truncate(prior_holds);
        out
    }

    #[inline(never)]
    pub(super) fn check_loop_access(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        inits: &[lang_syntax::syntax::LoopInit],
        body: ExprId,
        exit: Option<ExprId>,
        span: Span,
    ) -> Datum {
        let prior_holds = ledger.holds.len();
        let mut state_inits: Vec<&lang_syntax::syntax::LoopInit> = Vec::with_capacity(inits.len());
        let mut init_datums = Vec::with_capacity(inits.len());
        let mut slot_infos = Vec::with_capacity(inits.len());
        let iter_inits: Vec<IterInitInfo> = Vec::new();
        for init in inits {
            state_inits.push(init);
            let (d, info) = self.prepare_loop_state_init(ctx, ledger, init);
            init_datums.push(d);
            slot_infos.push(info);
        }

        if iter_inits.is_empty() {
            if let Some(unrolled) =
                self.try_unroll_const_recur(ctx, ledger, inits, body, exit, span)
            {
                ledger.holds.truncate(prior_holds);
                return unrolled;
            }

            if let Some((trav, coll_val)) =
                self.detect_recur_collection_traversal(ctx, ledger, inits, body, span)
            {
                let paths = ledger.iterable_result_paths(&coll_val);
                if !paths.is_empty() {
                    let before = Box::new(ledger.clone());
                    let mut alternatives = Vec::with_capacity(paths.len());
                    let mut joined_val = Datum::default();
                    let mut any_exit = false;
                    for (mut path_ledger, selected) in paths {
                        if let Some(slot) = path_ledger.slots.get_mut(&trav.coll_decl) {
                            slot.value = selected.clone();
                        }
                        let mut path_trav = trav.clone();
                        let sel_colls = selected.collection_results();
                        let sel_pending: BTreeSet<ResultOccurrence> = selected
                            .results()
                            .into_iter()
                            .filter(|item| path_ledger.result_pending(item))
                            .collect();
                        path_trav.covered = if !sel_colls.is_empty() {
                            selected
                                .guaranteed_collection_result(&path_ledger.choices)
                                .into_iter()
                                .collect()
                        } else {
                            sel_pending.iter().cloned().collect()
                        };
                        path_trav.collections = if !sel_colls.is_empty() {
                            sel_colls
                        } else {
                            sel_pending
                        };
                        let mut path_ctx = Box::new(ctx.clone());
                        let val = self.check_recur_loop_core(
                            &mut path_ctx,
                            &mut path_ledger,
                            &RecurLoopSpec {
                                state_inits: &state_inits,
                                slot_infos: &slot_infos,
                                iter_inits: &iter_inits,
                                prior_holds,
                                body,
                                exit,
                                span,
                            },
                            init_datums.clone(),
                            Some(path_trav),
                        );
                        let count = ctx.return_values.len();
                        ctx.return_values
                            .extend(path_ctx.return_values.into_iter().skip(count));
                        if path_ctx.reachable && !path_ledger.no_continuation {
                            any_exit = true;
                            joined_val = joined_val.joined(val);
                            alternatives.push(path_ledger);
                        }
                    }
                    ledger.holds.truncate(prior_holds);
                    if any_exit {
                        ledger.merge(&before, &alternatives);
                        return joined_val;
                    }
                    ctx.reachable = false;
                    ledger.no_continuation = true;
                    return Datum::default();
                }
                let out = self.check_recur_loop_core(
                    ctx,
                    ledger,
                    &RecurLoopSpec {
                        state_inits: &state_inits,
                        slot_infos: &slot_infos,
                        iter_inits: &iter_inits,
                        prior_holds,
                        body,
                        exit,
                        span,
                    },
                    init_datums,
                    Some(trav),
                );
                ledger.holds.truncate(prior_holds);
                return out;
            }
        }

        let out = self.check_recur_loop_core(
            ctx,
            ledger,
            &RecurLoopSpec {
                state_inits: &state_inits,
                slot_infos: &slot_infos,
                iter_inits: &iter_inits,
                prior_holds,
                body,
                exit,
                span,
            },
            init_datums,
            None,
        );
        ledger.holds.truncate(prior_holds);
        out
    }

    #[inline(never)]
    fn check_recur_loop_core(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        spec: &RecurLoopSpec<'_>,
        init_datums: Vec<Datum>,
        traversal: Option<RecurCollectionTraversal>,
    ) -> Datum {
        let RecurLoopSpec {
            state_inits,
            slot_infos,
            iter_inits,
            prior_holds,
            body,
            exit,
            span,
        } = *spec;
        let ast = self.ast(ctx.file);
        let entry = Box::new(ledger.clone());
        let entry_slots: BTreeSet<Span> = entry.slots.keys().copied().collect();
        let body_span = ast.expr(body).span;
        let has_range_cursor = slot_infos.iter().any(|s| s.is_range);
        let has_iters = !iter_inits.is_empty();
        let is_per_fold = has_iters && !state_inits.is_empty();
        // The source and initial accumulator are evaluated once. The fold
        // pattern, like the body, introduces a fresh binding on each pass.
        let repeated = if !has_iters {
            span
        } else if let Some(state) = state_inits.first() {
            Span::new(
                span.file,
                ast.pattern(state.pattern).span.start,
                body_span.end,
            )
        } else {
            body_span
        };
        let has_auto_exit = has_range_cursor || has_iters;
        let scope = ctx.scope;
        let program = self.program;
        let local_data = |s: Span| {
            s.file == scope.file
                && s.start >= scope.start
                && s.end <= scope.end
                && program.types.get(&s).is_some_and(|ty| {
                    !matches!(
                        ty,
                        Ty::Callable(_) | Ty::Unknown | Ty::Param(_) | Ty::Infer(_)
                    )
                })
        };
        let max_passes = 64 + entry.slots.len();
        let mut head = Box::new((*entry).clone());
        head.take_choice(span, 0);
        let mut head_datums = init_datums;
        let mut size_limit = None;
        let mut last_exit: Option<(Ledger, Datum)> = None;
        let mut covered_iter_results: Vec<bool> = iter_inits
            .iter()
            .map(|info| !info.source_results.is_empty())
            .collect();

        for _ in 1..=max_passes {
            self.recur_traversal_samples.remove(&span);
            self.recur_traversal_invalid.remove(&span);
            self.loop_breaks.remove(&span);
            let mut inside = Box::new((*head).clone());
            let mut local = Box::new(ctx.clone());
            local.scope = body_span;
            local.recur_owner = Some(span);
            local.recur_slots = slot_infos.to_vec();
            local.recur_entry_slots = entry_slots.clone();
            local.recur_prior_holds = prior_holds;
            local.recur_defer_depth = Some(local.defers.len());
            local.recur_traversal = traversal.clone();
            for ((init, datum), slot_info) in state_inits
                .iter()
                .zip(head_datums.iter())
                .zip(slot_infos.iter())
            {
                let mut bound_val = datum.clone();
                if slot_info.is_must_consume {
                    bound_val.clear_linear();
                    let pat_span = ast.pattern(init.pattern).span;
                    let pat_ty = self.ty(pat_span);
                    inside.record_linear(
                        &mut bound_val,
                        pat_span,
                        matches!(pat_ty, Ty::Array(_) | Ty::Map(..)),
                    );
                }
                self.bind(
                    &local,
                    &mut inside,
                    init.pattern,
                    &Storage {
                        mode: slot_info.mode,
                        ..Storage::default()
                    },
                    bound_val,
                    BindingSite::Declaration,
                );
            }
            let mut iter_sample_groups: Vec<(usize, BTreeSet<ResultOccurrence>)> = Vec::new();
            for (idx, iter_info) in iter_inits.iter().enumerate() {
                let mut bound_elem = iter_info.elem_datum.clone();
                if !iter_info.source_results.is_empty() {
                    bound_elem.clear_all_results();
                    bound_elem = results::receive_results(
                        self.program,
                        self.hir_scope(&local),
                        &mut inside,
                        &iter_info.elem_ty,
                        bound_elem,
                        ast.pattern(iter_info.pattern).span,
                    );
                    let iter_samples = bound_elem.results();
                    if !iter_samples.is_empty() {
                        inside.register_result_samples(&iter_samples, &iter_info.source_results);
                        iter_sample_groups.push((idx, iter_samples));
                    }
                }
                self.check_via_pattern(&local, iter_info.pattern, iter_info.mode);
                self.bind(
                    &local,
                    &mut inside,
                    iter_info.pattern,
                    &Storage {
                        mode: iter_info.mode,
                        ..Storage::default()
                    },
                    bound_elem,
                    BindingSite::ScopedPattern,
                );
            }
            let exit_val = if local.reachable {
                self.expr(&mut local, &mut inside, body)
            } else {
                Datum::default()
            };
            let mut jumps = self.recur_jumps.remove(&span).unwrap_or_default();
            let breaks = self.loop_breaks.remove(&span).unwrap_or_default();
            let samples = self
                .recur_traversal_samples
                .remove(&span)
                .unwrap_or_default();
            let traversal_invalid = self.recur_traversal_invalid.remove(&span);
            if has_iters {
                if local.reachable && !inside.no_continuation {
                    if is_per_fold {
                        let mut fold_val = exit_val;
                        if let Some(slot) = slot_infos.first() {
                            self.check_per_fold_step_mode(
                                &local,
                                &mut inside,
                                slot,
                                &mut fold_val,
                                body_span,
                            );
                        }
                        jumps.push((*inside, vec![fold_val]));
                    } else {
                        jumps.push((*inside, Vec::new()));
                    }
                } else if breaks.is_empty() && jumps.is_empty() {
                    covered_iter_results.fill(false);
                }
            } else if local.reachable && !inside.no_continuation {
                for &(idx, _) in &iter_sample_groups {
                    if let Some(flag) = covered_iter_results.get_mut(idx) {
                        *flag = false;
                    }
                }
                last_exit = Some((*inside, exit_val));
            }
            let all_jumps_cover = !samples.is_empty()
                && jumps.iter().all(|(backedge, _)| {
                    samples.iter().all(|item| {
                        backedge.inspected.contains(item)
                            && !backedge.lost_results.contains(&item.span)
                    })
                });
            if !jumps.is_empty() {
                let mut backedges = Vec::with_capacity(jumps.len() + 1);
                let mut next_datums = head_datums.clone();
                for (mut backedge, mut j_datums) in jumps {
                    if !samples.is_empty() {
                        backedge.forget_result_samples(&samples);
                    }
                    for (idx, isamples) in &iter_sample_groups {
                        let all_inspected = isamples.iter().all(|item| {
                            backedge.inspected.contains(item)
                                && !backedge.lost_results.contains(&item.span)
                        });
                        if !all_inspected && let Some(flag) = covered_iter_results.get_mut(*idx) {
                            *flag = false;
                        }
                        backedge.forget_result_samples(isamples);
                    }
                    backedge.loop_backedge_with_datums(
                        span,
                        repeated,
                        &entry,
                        local_data,
                        true,
                        &mut j_datums,
                    );
                    backedge.take_choice(span, 1);
                    backedges.push(backedge);
                    for (slot_d, mut j_d) in next_datums.iter_mut().zip(j_datums) {
                        if j_d.all_linear().is_empty() && j_d.results().is_empty() {
                            j_d.transform(&mut |origin| {
                                origin.branches.clear();
                                if origin.region.selection.len() > 1 {
                                    origin.region.selection.clear();
                                }
                            });
                        }
                        let mut merged = std::mem::take(slot_d).joined(j_d);
                        merged.compact_snapshot(local_data);
                        if merged.all_linear().is_empty()
                            && merged.results().is_empty()
                            && merged.size() > 16
                        {
                            merged.widen_snapshot_graph();
                        }
                        *slot_d = merged;
                    }
                }
                backedges.push((*head).clone());
                let mut next = Box::new((*head).clone());
                next.merge(&entry, &backedges);
                if *next != *head || next_datums != head_datums {
                    let size = next.size();
                    let limit = *size_limit
                        .get_or_insert_with(|| (entry.size() + size).saturating_mul(8).max(4096));
                    if size > limit {
                        break;
                    }
                    head = next;
                    head_datums = next_datums;
                    continue;
                }
            }
            ctx.return_values = local.return_values;

            if has_auto_exit {
                let mut guard_exit_ledger = (*head).clone();
                // The `else` / fold-exit runs only after the loop finishes,
                // so this loop's `HoldKind::Iteration` holds are released before evaluating it.
                guard_exit_ledger.holds.truncate(prior_holds);
                let guard_exit_val = if is_per_fold {
                    guard_exit_ledger
                        .slots
                        .retain(|id, _| entry.slots.contains_key(id));
                    head_datums.first().cloned().unwrap_or_default()
                } else if let Some(exit_expr) = exit {
                    let mut exit_ctx = Box::new(ctx.clone());
                    exit_ctx.scope = ast.expr(exit_expr).span;
                    for ((init, datum), slot_info) in state_inits
                        .iter()
                        .zip(head_datums.iter())
                        .zip(slot_infos.iter())
                    {
                        let mut bound_val = datum.clone();
                        if slot_info.is_must_consume {
                            bound_val.clear_linear();
                            let pat_span = ast.pattern(init.pattern).span;
                            let pat_ty = self.ty(pat_span);
                            guard_exit_ledger.record_linear(
                                &mut bound_val,
                                pat_span,
                                matches!(pat_ty, Ty::Array(_) | Ty::Map(..)),
                            );
                        }
                        self.bind(
                            &exit_ctx,
                            &mut guard_exit_ledger,
                            init.pattern,
                            &Storage {
                                mode: slot_info.mode,
                                ..Storage::default()
                            },
                            bound_val,
                            BindingSite::Declaration,
                        );
                    }
                    let mut val = self.expr(&mut exit_ctx, &mut guard_exit_ledger, exit_expr);
                    self.try_promote_exit_new(
                        &exit_ctx,
                        &guard_exit_ledger,
                        &mut val,
                        &entry_slots,
                        prior_holds,
                        false,
                    );
                    let start = ctx.return_values.len();
                    ctx.return_values
                        .extend(exit_ctx.return_values.into_iter().skip(start));
                    guard_exit_ledger
                        .slots
                        .retain(|id, _| entry.slots.contains_key(id));
                    val
                } else {
                    guard_exit_ledger
                        .slots
                        .retain(|id, _| entry.slots.contains_key(id));
                    Datum::default()
                };

                let mut alternatives = Vec::new();
                let mut out_val: Option<Datum> = None;
                if !guard_exit_ledger.no_continuation {
                    if !samples.is_empty() {
                        if let Some(trav) = &traversal
                            && !traversal_invalid
                            && all_jumps_cover
                            && !trav.covered.is_empty()
                        {
                            guard_exit_ledger.mark_inspected(trav.covered.iter().cloned());
                        }
                        guard_exit_ledger.forget_result_samples(&samples);
                    }
                    for (_, isamples) in &iter_sample_groups {
                        guard_exit_ledger.forget_result_samples(isamples);
                    }
                    for (idx, iter_info) in iter_inits.iter().enumerate() {
                        if !iter_info.source_results.is_empty()
                            && covered_iter_results.get(idx).copied().unwrap_or(false)
                        {
                            guard_exit_ledger.inspect(&iter_info.source_datum);
                        }
                    }
                    alternatives.push(guard_exit_ledger);
                    out_val = Some(guard_exit_val);
                }
                if let Some((mut body_exit_ledger, mut body_exit_val)) = last_exit {
                    if !samples.is_empty() {
                        body_exit_ledger.forget_result_samples(&samples);
                    }
                    for (_, isamples) in &iter_sample_groups {
                        body_exit_ledger.forget_result_samples(isamples);
                    }
                    body_exit_ledger.holds.truncate(prior_holds);
                    self.try_promote_exit_new(
                        ctx,
                        &body_exit_ledger,
                        &mut body_exit_val,
                        &entry_slots,
                        prior_holds,
                        false,
                    );
                    body_exit_ledger
                        .slots
                        .retain(|id, _| entry.slots.contains_key(id));
                    alternatives.push(body_exit_ledger);
                    out_val = Some(match out_val {
                        Some(prev) => prev.joined(body_exit_val),
                        None => body_exit_val,
                    });
                }
                for (mut break_ledger, mut break_val) in breaks {
                    if !samples.is_empty() {
                        break_ledger.forget_result_samples(&samples);
                    }
                    for (_, isamples) in &iter_sample_groups {
                        break_ledger.forget_result_samples(isamples);
                    }
                    break_ledger.holds.truncate(prior_holds);
                    self.try_promote_exit_new(
                        ctx,
                        &break_ledger,
                        &mut break_val,
                        &entry_slots,
                        prior_holds,
                        false,
                    );
                    break_ledger
                        .slots
                        .retain(|id, _| entry.slots.contains_key(id));
                    alternatives.push(break_ledger);
                    out_val = Some(match out_val {
                        Some(prev) => prev.joined(break_val),
                        None => break_val,
                    });
                }
                if !alternatives.is_empty() {
                    ledger.merge(&entry, &alternatives);
                    return out_val.unwrap_or_default();
                }
                ctx.reachable = false;
                ledger.no_continuation = true;
                return Datum::default();
            }

            let mut alternatives = Vec::new();
            let mut out_val: Option<Datum> = None;
            if let Some((mut exit_ledger, mut exit_val)) = last_exit {
                if !samples.is_empty() {
                    if let Some(trav) = &traversal
                        && !traversal_invalid
                        && all_jumps_cover
                        && !trav.covered.is_empty()
                    {
                        exit_ledger.mark_inspected(trav.covered.iter().cloned());
                    }
                    exit_ledger.forget_result_samples(&samples);
                }
                exit_ledger.holds.truncate(prior_holds);
                self.try_promote_exit_new(
                    ctx,
                    &exit_ledger,
                    &mut exit_val,
                    &entry_slots,
                    prior_holds,
                    false,
                );
                exit_ledger
                    .slots
                    .retain(|id, _| entry.slots.contains_key(id));
                alternatives.push(exit_ledger);
                out_val = Some(exit_val);
            }
            for (mut break_ledger, mut break_val) in breaks {
                if !samples.is_empty() {
                    break_ledger.forget_result_samples(&samples);
                }
                break_ledger.holds.truncate(prior_holds);
                self.try_promote_exit_new(
                    ctx,
                    &break_ledger,
                    &mut break_val,
                    &entry_slots,
                    prior_holds,
                    false,
                );
                break_ledger
                    .slots
                    .retain(|id, _| entry.slots.contains_key(id));
                alternatives.push(break_ledger);
                out_val = Some(match out_val {
                    Some(prev) => prev.joined(break_val),
                    None => break_val,
                });
            }
            if !alternatives.is_empty() {
                if alternatives.len() == 1 {
                    *ledger = alternatives.remove(0);
                } else {
                    ledger.merge(&entry, &alternatives);
                }
                return out_val.unwrap_or_default();
            }
            ctx.reachable = false;
            ledger.no_continuation = true;
            return Datum::default();
        }
        self.diagnostics.push(Diagnostic::unsupported_at(
            span,
            "could not stabilize recur loop provenance",
        ));
        Datum::default()
    }

    pub(super) fn check_recur_jump(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        args: &[lang_syntax::syntax::RecurArg],
        span: Span,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let slots = ctx.recur_slots.clone();
        let has_named = args.iter().any(|a| a.name.is_some());
        let mut next_datums: Vec<Datum> = vec![Datum::default(); slots.len()];
        let mut check_spans: Vec<Span> = vec![span; slots.len()];
        let mut assigned: Vec<bool> = vec![false; slots.len()];

        // Evaluate explicit arguments (named or positional) and check mode authority.
        if has_named {
            for arg in args {
                let arg_span = ast.expr(arg.value).span;
                let Some(name) = &arg.name else { continue };
                let mut target_idx = None;
                for (idx, slot) in slots.iter().enumerate() {
                    if slot.is_range {
                        if slot.lo_name.as_deref() == Some(name.value.as_str())
                            || slot.hi_name.as_deref() == Some(name.value.as_str())
                        {
                            target_idx = Some(idx);
                            break;
                        }
                    } else if slot.name.as_deref() == Some(name.value.as_str()) {
                        target_idx = Some(idx);
                        break;
                    }
                }
                let mut d = self.expr(ctx, ledger, arg.value);
                if ledger
                    .loop_snapshot(&d)
                    .origins()
                    .any(|origin| origin.draft.is_some())
                {
                    self.error(Code::E0607, arg_span, "draft cannot escape via recur jump");
                }
                if let Some(idx) = target_idx
                    && let Some(slot) = slots.get(idx)
                    && !slot.is_range
                {
                    self.check_recur_arg_mode(ctx, ledger, slot, arg, &mut d, arg_span);
                    if let Some(cell) = next_datums.get_mut(idx) {
                        *cell = d;
                    }
                    if let Some(cell) = check_spans.get_mut(idx) {
                        *cell = arg_span;
                    }
                    if let Some(cell) = assigned.get_mut(idx) {
                        *cell = true;
                    }
                }
            }
        } else {
            for (idx, arg) in args.iter().enumerate() {
                let arg_span = ast.expr(arg.value).span;
                if let Expr::Range {
                    start: Some(s),
                    end: Some(e),
                    ..
                } = ast.expr(arg.value).value
                {
                    self.expr(ctx, ledger, s);
                    self.expr(ctx, ledger, e);
                    if let Some(cell) = assigned.get_mut(idx) {
                        *cell = true;
                    }
                } else {
                    let mut d = self.expr(ctx, ledger, arg.value);
                    if ledger
                        .loop_snapshot(&d)
                        .origins()
                        .any(|origin| origin.draft.is_some())
                    {
                        self.error(Code::E0607, arg_span, "draft cannot escape via recur jump");
                    }
                    if let Some(slot) = slots.get(idx) {
                        if !slot.is_range {
                            self.check_recur_arg_mode(ctx, ledger, slot, arg, &mut d, arg_span);
                            if let Some(cell) = next_datums.get_mut(idx) {
                                *cell = d;
                            }
                            if let Some(cell) = check_spans.get_mut(idx) {
                                *cell = arg_span;
                            }
                        }
                        if let Some(cell) = assigned.get_mut(idx) {
                            *cell = true;
                        }
                    }
                }
            }
        }

        // Carry forward omitted / wildcard slots from current header bindings.
        for ((slot, &was_assigned), next_slot) in slots
            .iter()
            .zip(assigned.iter())
            .zip(next_datums.iter_mut())
        {
            if was_assigned || slot.is_range {
                continue;
            }
            if let Some(decl) = slot.decl
                && let Some(cur_slot) = ledger.slots.get(&decl).cloned()
            {
                let mut d = cur_slot.value;
                if slot.is_must_consume {
                    self.consume_linear(ctx, ledger, &mut d);
                }
                if slot.mode == Mode::Mut {
                    d.requires_new = true;
                    for r in &mut d.roots {
                        r.new = true;
                    }
                }
                *next_slot = d;
            }
        }

        if ctx.reachable {
            let target_depth = ctx.recur_defer_depth.unwrap_or(ctx.defers.len());
            let esc: Vec<&Datum> = next_datums.iter().collect();
            self.run_defers_with_escaping(ctx, ledger, target_depth, &esc);
            for (d, &arg_span) in next_datums.iter().zip(check_spans.iter()) {
                self.check_live(
                    ctx,
                    ledger,
                    d,
                    arg_span,
                    "recur argument was consumed by defer",
                );
            }
            if let Some(owner) = ctx.recur_owner {
                if let Some(trav) = &ctx.recur_traversal {
                    let is_lo_plus_one = |expr_id: ExprId| -> bool {
                        match &ast.expr(expr_id).value {
                            Expr::Binary { left, op, right } if op.value == "+" => {
                                let is_lo = |e: ExprId| {
                                    matches!(
                                        &ast.expr(e).value,
                                        Expr::Path(p)
                                            if self.declaration(p.span) == Some(trav.lo_decl)
                                    )
                                };
                                let is_one = |e: ExprId| {
                                    matches!(
                                        &ast.expr(e).value,
                                        Expr::Literal(lit)
                                            if lit.kind == LiteralKind::Int && lit.text == "1"
                                    )
                                };
                                (is_lo(*left) && is_one(*right)) || (is_one(*left) && is_lo(*right))
                            }
                            _ => false,
                        }
                    };
                    let valid_step = if has_named {
                        let lo_ok = args.iter().any(|a| {
                            a.name.as_ref().is_some_and(|n| n.value == trav.lo_name)
                                && is_lo_plus_one(a.value)
                        });
                        let hi_untouched = trav.single_cursor
                            || !args.iter().any(|a| {
                                a.name.as_ref().is_some_and(|n| {
                                    slots
                                        .get(trav.slot_index)
                                        .and_then(|s| s.hi_name.as_deref())
                                        == Some(n.value.as_str())
                                })
                            });
                        lo_ok && hi_untouched
                    } else if trav.single_cursor {
                        args.get(trav.slot_index)
                            .is_some_and(|arg| is_lo_plus_one(arg.value))
                    } else {
                        args.get(trav.slot_index).is_some_and(|arg| {
                            let Expr::Range {
                                start: Some(next_s),
                                end: Some(next_e),
                                inclusive: false,
                            } = ast.expr(arg.value).value
                            else {
                                return false;
                            };
                            let same_hi = matches!(
                                &ast.expr(next_e).value,
                                Expr::Path(p)
                                    if trav.hi_decl.is_some()
                                        && self.declaration(p.span) == trav.hi_decl
                            );
                            same_hi && is_lo_plus_one(next_s)
                        })
                    };
                    if !valid_step {
                        self.recur_traversal_invalid.insert(owner);
                    }
                }
                self.recur_jumps
                    .entry(owner)
                    .or_default()
                    .push((ledger.clone(), next_datums));
            }
        }
        ctx.reachable = false;
        ledger.no_continuation = true;
        Datum::default()
    }

    pub(super) fn check_loop_break(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        value: Option<ExprId>,
        span: Span,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let val = value.map(|e| self.expr(ctx, ledger, e)).unwrap_or_default();
        let val_span = value.map_or(span, |e| ast.expr(e).span);
        if ledger
            .loop_snapshot(&val)
            .origins()
            .any(|origin| origin.draft.is_some())
        {
            self.error(Code::E0607, val_span, "draft cannot escape via 'leave'");
        }
        if ctx.reachable {
            let target_depth = ctx.recur_defer_depth.unwrap_or(ctx.defers.len());
            let esc = [&val];
            self.run_defers_with_escaping(ctx, ledger, target_depth, &esc);
            self.check_live(
                ctx,
                ledger,
                &val,
                val_span,
                "leave value was consumed by defer",
            );
            if let Some(owner) = ctx.recur_owner {
                self.loop_breaks
                    .entry(owner)
                    .or_default()
                    .push((ledger.clone(), val));
            }
        }
        ctx.reachable = false;
        ledger.no_continuation = true;
        Datum::default()
    }

    pub(super) fn check_loop_continue(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        value: Option<ExprId>,
        span: Span,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let slots = ctx.recur_slots.clone();
        let mut next_datums = Vec::new();
        let val_span = value.map_or(span, |e| ast.expr(e).span);
        if let Some(val_expr) = value {
            let d = self.expr(ctx, ledger, val_expr);
            if ledger
                .loop_snapshot(&d)
                .origins()
                .any(|origin| origin.draft.is_some())
            {
                self.error(Code::E0607, val_span, "draft cannot escape via 'onward'");
            }
            if !slots.is_empty() {
                next_datums.push(d);
            }
        } else if !slots.is_empty() {
            next_datums.push(Datum::default());
        }
        if ctx.reachable {
            let target_depth = ctx.recur_defer_depth.unwrap_or(ctx.defers.len());
            let esc: Vec<&Datum> = next_datums.iter().collect();
            self.run_defers_with_escaping(ctx, ledger, target_depth, &esc);
            for d in &next_datums {
                self.check_live(
                    ctx,
                    ledger,
                    d,
                    val_span,
                    "onward value was consumed by defer",
                );
            }
            if let (Some(slot), Some(d)) = (slots.first(), next_datums.first_mut()) {
                self.check_per_fold_step_mode(ctx, ledger, slot, d, val_span);
            }
            if let Some(owner) = ctx.recur_owner {
                self.recur_jumps
                    .entry(owner)
                    .or_default()
                    .push((ledger.clone(), next_datums));
            }
        }
        ctx.reachable = false;
        ledger.no_continuation = true;
        Datum::default()
    }

    fn check_per_fold_step_mode(
        &mut self,
        ctx: &Context,
        ledger: &mut Ledger,
        slot: &RecurSlotAccess,
        d: &mut Datum,
        span: Span,
    ) {
        if slot.is_must_consume {
            self.consume_linear(ctx, ledger, d);
        }
        match slot.mode {
            Mode::Plain => {
                if !slot.is_must_consume
                    && d.all_linear().is_empty()
                    && d.roots.iter().all(|r| r.new || r.mode == Access::Immutable)
                {
                    d.freeze();
                } else if !slot.is_must_consume && d.writers() {
                    self.error(
                        Code::E0510,
                        span,
                        "plain fold accumulator requires an immutable snapshot or new value",
                    );
                }
            }
            Mode::Ref => {
                d.receive_binding(Access::Ref);
            }
            Mode::Shared => {
                if !d.roots.is_empty() && !d.writers() {
                    self.error(
                        Code::E0510,
                        span,
                        "^mut fold accumulator requires writable authority",
                    );
                }
                if let Some(decl) = slot.decl
                    && d.writers()
                {
                    self.require_shared_local(ctx, decl, d);
                }
                d.receive_binding(Access::Shared);
            }
            Mode::Mut => {
                self.try_promote_exit_new(
                    ctx,
                    ledger,
                    d,
                    &ctx.recur_entry_slots,
                    ctx.recur_prior_holds,
                    false,
                );
                let is_exclusive_new =
                    d.requires_new || d.trivially_fresh || d.roots.iter().all(|r| r.new);
                if !d.roots.is_empty() && !is_exclusive_new {
                    self.error(
                        Code::E0510,
                        span,
                        "mut fold accumulator requires an exclusive new value",
                    );
                }
            }
            Mode::Via | Mode::New => {}
        }
    }

    #[inline(never)]
    fn check_recur_arg_mode(
        &mut self,
        ctx: &Context,
        ledger: &mut Ledger,
        slot: &RecurSlotAccess,
        arg: &lang_syntax::syntax::RecurArg,
        d: &mut Datum,
        arg_span: Span,
    ) {
        if slot.is_must_consume {
            self.consume_linear(ctx, ledger, d);
        }
        match slot.mode {
            Mode::Plain => {
                if !slot.is_must_consume
                    && d.all_linear().is_empty()
                    && d.roots.iter().all(|r| r.new || r.mode == Access::Immutable)
                {
                    d.freeze();
                } else if !slot.is_must_consume && d.writers() {
                    self.error(
                        Code::E0510,
                        arg_span,
                        "plain recur state slot requires an immutable snapshot or new value",
                    );
                }
            }
            Mode::Ref => {
                if arg.mode != Mode::Ref && !d.roots.is_empty() {
                    self.error(
                        Code::E0357,
                        arg_span,
                        "ref recur state slot requires explicit 'ref' on recur(...) argument",
                    );
                }
                d.receive_binding(Access::Ref);
            }
            Mode::Shared => {
                if arg.mode != Mode::Shared && !d.roots.is_empty() {
                    self.error(
                        Code::E0510,
                        arg_span,
                        "^mut recur state slot requires explicit '^mut' on recur(...) argument",
                    );
                } else if !d.roots.is_empty() && !d.writers() {
                    self.error(
                        Code::E0510,
                        arg_span,
                        "^mut recur state slot requires writable authority",
                    );
                }
                if let Some(decl) = slot.decl
                    && d.writers()
                {
                    self.require_shared_local(ctx, decl, d);
                }
                d.receive_binding(Access::Shared);
            }
            Mode::Mut => {
                let is_self_slot = slot.decl.is_some_and(|decl| {
                    matches!(
                        &self.ast(ctx.file).expr(arg.value).value,
                        Expr::Path(p) if self.declaration(p.span) == Some(decl)
                    )
                });
                let is_exclusive_new =
                    is_self_slot || d.requires_new || d.roots.iter().all(|r| r.new);
                if !d.roots.is_empty() && !is_exclusive_new {
                    self.error(
                        Code::E0510,
                        arg_span,
                        "mut recur state slot requires an exclusive new value",
                    );
                }
                if is_self_slot {
                    d.requires_new = true;
                    for r in &mut d.roots {
                        r.new = true;
                    }
                }
            }
            Mode::Via | Mode::New => {}
        }
    }

    fn prepare_in_source(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        source: ExprId,
        pattern: lang_syntax::syntax::PatternId,
    ) -> (bool, Datum, Datum, BTreeSet<ResultOccurrence>, Ty) {
        let ast = self.ast(ctx.file);
        let source_span = ast.expr(source).span;
        let (is_range, source_datum) =
            if let Expr::Range { start, end, .. } = ast.expr(source).value {
                if let Some(s) = start {
                    self.expr(ctx, ledger, s);
                }
                if let Some(e) = end {
                    self.expr(ctx, ledger, e);
                }
                (true, Datum::default())
            } else {
                (false, self.expr(ctx, ledger, source))
            };
        let elem_datum = if is_range {
            Datum::default()
        } else {
            let mut source_ty = self.ty(source_span).clone();
            while let Ty::Refined(inner, _) = source_ty {
                source_ty = *inner;
            }
            if let Some(elem_ty) = source_ty.as_set(&self.program.hir).cloned() {
                if self.program.is_must_consume(&elem_ty) {
                    self.error(
                        Code::E0553,
                        source_span,
                        "cannot iterate over a container of must-consume values; use destructive extraction",
                    );
                }
                self.project_observed_with_ty(
                    ctx,
                    ledger,
                    &source_datum,
                    (Coordinate::MapKey, Mode::Plain, source_span),
                    &elem_ty,
                )
            } else {
                match &source_ty {
                    Ty::Array(member) => {
                        if self.program.is_must_consume(&member.ty) {
                            self.error(
                                Code::E0553,
                                source_span,
                                "cannot iterate over a container of must-consume values; use destructive extraction",
                            );
                        }
                        self.project_observed_with_ty(
                            ctx,
                            ledger,
                            &source_datum,
                            (Coordinate::Dynamic, member.mode.mode, source_span),
                            &member.ty,
                        )
                    }
                    Ty::Bytes => Datum::default(),
                    Ty::Map(k, v) => {
                        if self.program.is_must_consume(&v.ty) || self.program.is_must_consume(k) {
                            self.error(
                                Code::E0553,
                                source_span,
                                "cannot iterate over a container of must-consume values; use destructive extraction",
                            );
                        }
                        let pair_access = if source_datum.writers() {
                            Access::Mut
                        } else if source_datum.roots.iter().any(|r| r.mode == Access::Ref) {
                            Access::Ref
                        } else {
                            Access::Immutable
                        };
                        let mut pair =
                            Datum::source(source_span, pair_access, source_datum.requires_new);
                        let kd = self.project_observed_with_ty(
                            ctx,
                            ledger,
                            &source_datum,
                            (Coordinate::MapKey, Mode::Plain, source_span),
                            k,
                        );
                        let vd = self.project_observed_with_ty(
                            ctx,
                            ledger,
                            &source_datum,
                            (Coordinate::Dynamic, v.mode.mode, source_span),
                            &v.ty,
                        );
                        pair.members.insert(Coordinate::Index("0".into()), kd);
                        pair.members.insert(Coordinate::Index("1".into()), vd);
                        pair
                    }
                    _ => Datum::default(),
                }
            }
        };
        let source_results = if !is_range {
            source_datum.results()
        } else {
            BTreeSet::new()
        };
        let elem_ty = self.ty(ast.pattern(pattern).span).clone();
        (is_range, source_datum, elem_datum, source_results, elem_ty)
    }

    #[inline(never)]
    pub(super) fn check_array_comp(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        parts: (Mode, lang_syntax::syntax::PatternId, ExprId, ExprId),
        span: Span,
    ) -> Datum {
        let (mode, pattern, source, body) = parts;
        self.check_in_generator(
            ctx,
            ledger,
            (mode, pattern, source),
            InGenKind::Array(body),
            span,
        )
    }

    #[inline(never)]
    pub(super) fn check_map_comp(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        parts: (Mode, lang_syntax::syntax::PatternId, ExprId, ExprId, ExprId),
        span: Span,
    ) -> Datum {
        let (mode, pattern, source, key, value) = parts;
        self.check_in_generator(
            ctx,
            ledger,
            (mode, pattern, source),
            InGenKind::Map { key, value },
            span,
        )
    }

    fn check_in_generator(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        (mode, pattern, source): (Mode, lang_syntax::syntax::PatternId, ExprId),
        gen_kind: InGenKind,
        span: Span,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let source_span = ast.expr(source).span;
        let body_span = match gen_kind {
            InGenKind::Array(body) => ast.expr(body).span,
            InGenKind::Map { key, value } => ast.expr(key).span.join(ast.expr(value).span),
        };
        let (is_range, source_datum, elem_datum, source_results, elem_ty) =
            self.prepare_in_source(ctx, ledger, source, pattern);

        let prior_holds = ledger.holds.len();
        if !is_range && !source_datum.roots.is_empty() {
            ledger.holds.push((
                HoldKind::Iteration,
                Mode::Ref,
                source_datum.clone(),
                source_span,
            ));
        }

        let entry = Box::new(ledger.clone());
        let scope = ctx.scope;
        let program = self.program;
        let local_data = |s: Span| {
            s.file == scope.file
                && s.start >= scope.start
                && s.end <= scope.end
                && program.types.get(&s).is_some_and(|ty| {
                    !matches!(
                        ty,
                        Ty::Callable(_) | Ty::Unknown | Ty::Param(_) | Ty::Infer(_)
                    )
                })
        };

        let elem_is_linear = match gen_kind {
            InGenKind::Array(_) => self.program.is_must_consume(self.ty(body_span)),
            InGenKind::Map { key, value } => {
                let key_span = ast.expr(key).span;
                let val_span = ast.expr(value).span;
                if self.program.is_must_consume(self.ty(key_span))
                    || self.program.is_must_consume(self.ty(val_span))
                {
                    self.error(
                        Code::E0625,
                        span,
                        "map comprehension cannot produce must-consume keys or values; use Map::replace in a recur loop",
                    );
                }
                false
            }
        };
        let elem_access = self.member_schema(span, &Coordinate::Dynamic).0;

        let max_passes = 64 + entry.slots.len();
        let mut head = Box::new((*entry).clone());
        head.take_choice(span, 0);
        let mut acc_datum = Datum::source(span, Access::Mut, true);
        let mut last_body_exit: Option<Ledger> = None;
        let mut covered_source_results = !source_results.is_empty();

        for _ in 1..=max_passes {
            let mut inside = Box::new((*head).clone());
            let mut local = Box::new(ctx.clone());
            local.scope = body_span;
            local.recur_owner = None;
            local.recur_slots.clear();
            local.recur_entry_slots.clear();
            local.recur_prior_holds = 0;
            local.recur_traversal = None;

            let mut bound_elem = elem_datum.clone();
            let mut iter_samples = BTreeSet::new();
            if !source_results.is_empty() {
                bound_elem.clear_all_results();
                bound_elem = results::receive_results(
                    self.program,
                    self.hir_scope(&local),
                    &mut inside,
                    &elem_ty,
                    bound_elem,
                    ast.pattern(pattern).span,
                );
                iter_samples = bound_elem.results();
                if !iter_samples.is_empty() {
                    inside.register_result_samples(&iter_samples, &source_results);
                }
            }
            self.check_via_pattern(&local, pattern, mode);
            self.bind(
                &local,
                &mut inside,
                pattern,
                &Storage {
                    mode,
                    ..Storage::default()
                },
                bound_elem,
                BindingSite::ScopedPattern,
            );
            let (mut iter_val, mut map_key_val) = match gen_kind {
                InGenKind::Array(body) => {
                    let v = if local.reachable {
                        self.expr(&mut local, &mut inside, body)
                    } else {
                        Datum::default()
                    };
                    (v, Datum::default())
                }
                InGenKind::Map { key, value } => {
                    let k = if local.reachable {
                        self.expr(&mut local, &mut inside, key)
                    } else {
                        Datum::default()
                    };
                    let v = if local.reachable && !inside.no_continuation {
                        self.expr(&mut local, &mut inside, value)
                    } else {
                        Datum::default()
                    };
                    (v, k)
                }
            };
            let ret_start = ctx.return_values.len();
            ctx.return_values
                .extend(local.return_values.drain(ret_start..));

            let body_reached_end = local.reachable && !inside.no_continuation;
            if body_reached_end {
                if !iter_samples.is_empty() {
                    let all_inspected = iter_samples.iter().all(|item| {
                        inside.inspected.contains(item) && !inside.lost_results.contains(&item.span)
                    });
                    if !all_inspected {
                        covered_source_results = false;
                    }
                    inside.forget_result_samples(&iter_samples);
                }
                match gen_kind {
                    InGenKind::Array(_) => {
                        if elem_is_linear {
                            self.consume_linear(&local, &mut inside, &mut iter_val);
                        }
                        let received =
                            self.receive_member(&local, &inside, iter_val, elem_access, body_span);
                        let slot = acc_datum.members.entry(Coordinate::Dynamic).or_default();
                        *slot = std::mem::take(slot).joined(received);
                        if elem_is_linear && acc_datum.all_linear().is_empty() {
                            inside.record_linear(&mut acc_datum, span, true);
                        }
                    }
                    InGenKind::Map { key, value } => {
                        let key_span = ast.expr(key).span;
                        let val_span = ast.expr(value).span;
                        // Duplicate keys may overwrite earlier entries, so uninspected fallible
                        // keys or values cannot hide inside the resulting map (`E0720`).
                        map_key_val.forget_results();
                        iter_val.forget_results();
                        let received_k = self.receive_member(
                            &local,
                            &inside,
                            map_key_val,
                            Access::Immutable,
                            key_span,
                        );
                        let kslot = acc_datum.members.entry(Coordinate::MapKey).or_default();
                        *kslot = std::mem::take(kslot).joined(received_k);
                        let received_v =
                            self.receive_member(&local, &inside, iter_val, elem_access, val_span);
                        let vslot = acc_datum.members.entry(Coordinate::Dynamic).or_default();
                        *vslot = std::mem::take(vslot).joined(received_v);
                    }
                }
                last_body_exit = Some((*inside).clone());

                let mut backedge = *inside;
                let mut extra = [acc_datum.clone()];
                backedge.loop_backedge_with_datums(
                    span, body_span, &entry, local_data, true, &mut extra,
                );
                backedge.take_choice(span, 1);
                let mut next_acc = extra.into_iter().next().unwrap_or_default();
                next_acc.compact_snapshot(local_data);

                let mut next_head = (*entry).clone();
                next_head.merge(&entry, &[(*head).clone(), backedge]);
                if next_head == *head && next_acc == acc_datum {
                    break;
                }
                *head = next_head;
                acc_datum = next_acc;
            } else {
                covered_source_results = false;
                break;
            }
        }

        if let Some(mut exit_ledger) = last_body_exit {
            exit_ledger
                .slots
                .retain(|id, _| entry.slots.contains_key(id));
            ledger.merge(&entry, &[(*entry).clone(), exit_ledger]);
        }
        ledger.holds.truncate(prior_holds);
        if !source_results.is_empty() && covered_source_results {
            ledger.inspect(&source_datum);
        }
        for root in &mut acc_datum.roots {
            root.alloc_region = ctx.active_region;
        }
        if elem_is_linear {
            acc_datum.clear_linear();
            ledger.record_linear(&mut acc_datum, span, true);
        }
        acc_datum
    }
}

#[derive(Clone, Copy)]
enum InGenKind {
    Array(ExprId),
    Map { key: ExprId, value: ExprId },
}
