use lang_source::span::Span;
use std::collections::HashSet;

use lang_source::diag::{Code, Diagnostic};
use lang_syntax::syntax::{
    Ast, Condition, Expr, ExprId, Member, Pattern, PatternId, StmtId, StmtKind, StringPart,
    Transfer, TypeId,
};

use super::{Frame, Walk};
use crate::{DefinitionId, DefinitionKind};

impl Walk<'_> {
    fn check_propagation(&mut self, span: Span) {
        if self.funcs == 0 {
            let message = if self.in_barrier > 0 {
                "propagation cannot escape a defer or ctl handler boundary"
            } else {
                "propagation requires an enclosing function"
            };
            self.report(Code::E0707, span, message);
        }
    }

    pub(super) fn expr(&mut self, id: ExprId) {
        let node = self.ast.expr(id);
        match &node.value {
            Expr::Path(path) => self.path(path),
            Expr::Block {
                statements,
                helpers,
            } => self.block(statements, helpers),
            Expr::Unary { op, value } => {
                if op.value == "^" {
                    self.check_propagation(op.span);
                }
                self.expr(*value);
            }
            Expr::Binary { left, right, .. } => {
                self.expr(*left);
                self.expr(*right);
            }
            Expr::Cast { value, target } => {
                self.expr(*value);
                self.ty(*target);
            }
            Expr::Pipeline {
                value,
                target,
                propagate,
                ..
            } => {
                if let Some(span) = propagate {
                    self.check_propagation(*span);
                }
                self.expr(*value);
                self.expr(*target);
            }
            Expr::In { value, target, .. } => {
                self.expr(*value);
                match target {
                    lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                        if let Some(s) = start {
                            self.expr(*s);
                        }
                        if let Some(e) = end {
                            self.expr(*e);
                        }
                    }
                    lang_syntax::syntax::InTarget::Expr(e) => self.expr(*e),
                }
            }
            Expr::Derive {
                base,
                draft,
                body,
                shorthand,
                ..
            } => {
                self.expr(*base);
                self.frames.push(Frame::default());
                let prev_top = std::mem::replace(&mut self.fn_top_block, false);
                self.in_tail_jump_barrier += 1;
                if draft.value != "_" {
                    self.declare_derive_draft(draft, *shorthand);
                }
                self.expr(*body);
                self.in_tail_jump_barrier -= 1;
                self.fn_top_block = prev_top;
                self.frames.pop();
            }
            Expr::Interpolated(parts) => {
                for part in parts {
                    if let StringPart::Interpolation(id) = part {
                        self.expr(*id);
                    }
                }
            }
            Expr::Member { base, member, .. } => {
                self.expr(*base);
                self.member(member);
            }
            Expr::Raw { base, .. } => self.expr(*base),
            Expr::Index { base, index, .. } => {
                self.expr(*base);
                self.expr(*index);
            }
            Expr::Range { start, end, .. } => {
                for &id in start.iter().chain(end) {
                    self.expr(id);
                }
            }
            Expr::Call { callee, args } => {
                self.expr(*callee);
                for argument in args {
                    self.expr(argument.value);
                }
            }
            Expr::Wrap { path, args } => {
                self.path(path);
                for argument in args {
                    self.expr(argument.value);
                }
            }
            Expr::DynamicMember { path, member, args } => {
                self.path(path);
                self.expr(*member);
                for argument in args.iter().flatten() {
                    self.expr(argument.value);
                }
            }
            Expr::Record {
                name,
                fields,
                spread,
            } => {
                if let Some(name) = name {
                    self.path(name);
                }
                let mut names = HashSet::new();
                for field in fields {
                    if !names.insert(&field.name.value) {
                        self.report(Code::E0210, field.name.span, "duplicate record field");
                    }
                    self.storage(&field.storage);
                    if let Some(value) = field.explicit_value() {
                        self.expr(value);
                    } else {
                        self.resolve_name(&field.name);
                    }
                }
                if let Some(spread) = spread {
                    self.expr(*spread);
                }
            }
            Expr::MappedRecord {
                name,
                storage,
                pattern,
                iterable,
                key,
                value,
            } => {
                if let Some(name) = name {
                    self.path(name);
                }
                self.expr(*iterable);
                self.frames.push(Frame::default());
                self.bind_pattern(*pattern, false);
                self.storage(storage);
                self.expr(*key);
                self.expr(*value);
                self.frames.pop();
            }
            Expr::MappedTuple {
                pattern,
                iterable,
                value,
            } => {
                self.expr(*iterable);
                self.frames.push(Frame::default());
                self.bind_pattern(*pattern, false);
                self.expr(*value);
                self.frames.pop();
            }
            Expr::Array(values) | Expr::Tuple(values) => {
                for &value in values {
                    self.expr(value);
                }
            }
            Expr::ArrayComp {
                pattern,
                source,
                body,
                ..
            } => {
                self.expr(*source);
                self.frames.push(Frame::default());
                self.bind_pattern(*pattern, false);
                let prev_recurs = std::mem::take(&mut self.recurs);
                let prev_top = std::mem::replace(&mut self.fn_top_block, false);
                self.expr(*body);
                self.fn_top_block = prev_top;
                self.recurs = prev_recurs;
                self.frames.pop();
            }
            Expr::MapComp {
                pattern,
                source,
                key,
                value,
                ..
            } => {
                self.expr(*source);
                self.frames.push(Frame::default());
                self.bind_pattern(*pattern, false);
                let prev_recurs = std::mem::take(&mut self.recurs);
                let prev_top = std::mem::replace(&mut self.fn_top_block, false);
                self.expr(*key);
                self.expr(*value);
                self.fn_top_block = prev_top;
                self.recurs = prev_recurs;
                self.frames.pop();
            }
            Expr::Map(entries) => {
                for &(key, value) in entries {
                    self.expr(key);
                    self.expr(value);
                }
            }
            Expr::Quote(target) => match target {
                lang_syntax::syntax::QuoteTarget::Type(ty) => self.ty(*ty),
                lang_syntax::syntax::QuoteTarget::Effect(path) => self.resolve_effect_path(path),
                lang_syntax::syntax::QuoteTarget::DynamicMember {
                    is_effect,
                    path,
                    member,
                } => {
                    if *is_effect {
                        self.resolve_effect_path(path);
                    } else {
                        self.path(path);
                    }
                    let prev_in_ty = std::mem::replace(&mut self.in_type_expr, false);
                    self.expr(*member);
                    self.in_type_expr = prev_in_ty;
                }
            },
            Expr::Meta(inner) => {
                let prev_funcs = std::mem::take(&mut self.funcs);
                let prev_recurs = std::mem::take(&mut self.recurs);
                let prev_top = std::mem::replace(&mut self.fn_top_block, false);
                self.in_barrier += 1;
                self.in_tail_jump_barrier += 1;
                self.expr(*inner);
                self.in_tail_jump_barrier -= 1;
                self.in_barrier -= 1;
                self.fn_top_block = prev_top;
                self.recurs = prev_recurs;
                self.funcs = prev_funcs;
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                self.condition(condition, *yes);
                if let Some(no) = no {
                    self.expr(*no);
                }
            }
            Expr::Per {
                is_meta,
                source,
                pattern,
                state,
                spec,
                body,
                exit,
                ..
            } => {
                if *is_meta {
                    self.expr(*source);
                    let prev_recurs = std::mem::take(&mut self.recurs);
                    self.frames.push(Frame::default());
                    self.bind_pattern(*pattern, false);
                    self.expr(*body);
                    self.frames.pop();
                    self.recurs = prev_recurs;
                    return;
                }
                self.expr(*source);
                if let Some(st) = state {
                    self.expr(st.value);
                }
                let is_range_cursor = matches!(
                    self.ast.expr(*source).value,
                    Expr::Range {
                        start: Some(_),
                        end: Some(_),
                        ..
                    }
                ) && {
                    let mut cur = *pattern;
                    while let Pattern::Typed { pattern: inner, .. } = &self.ast.pattern(cur).value {
                        cur = *inner;
                    }
                    matches!(self.ast.pattern(cur).value, Pattern::Binding(_, _))
                };
                self.frames.push(Frame::default());
                if let Some(st) = state {
                    self.bind_pattern(st.pattern, false);
                }
                if is_range_cursor {
                    self.frames.push(Frame::default());
                    self.bind_pattern(*pattern, false);
                }
                self.hoist(&spec.helpers);
                for &helper in &spec.helpers {
                    self.statement(helper);
                }
                for inv in &spec.invariants {
                    match &inv.kind {
                        lang_syntax::syntax::WhereProofKind::Entry(pred)
                        | lang_syntax::syntax::WhereProofKind::Exit(pred) => {
                            self.refinement_pred(pred, false);
                        }
                        lang_syntax::syntax::WhereProofKind::Recur(measures) => {
                            for &m in measures {
                                self.expr(m);
                            }
                        }
                    }
                }
                if !is_range_cursor {
                    self.frames.push(Frame::default());
                    self.bind_pattern(*pattern, false);
                }
                let prev_top = std::mem::replace(&mut self.fn_top_block, false);
                self.recurs.push(super::LoopTarget::Per);
                self.expr(*body);
                self.recurs.pop();
                self.fn_top_block = prev_top;
                self.frames.pop();
                if let Some(exit) = exit {
                    self.expr(*exit);
                }
                self.frames.pop();
            }
            Expr::Loop {
                inits,
                spec,
                body,
                exit,
                ..
            } => {
                for init in inits {
                    self.expr(init.value);
                }
                self.frames.push(Frame::default());
                let mut slot_names: Vec<(String, DefinitionId)> = Vec::new();
                for init in inits {
                    self.bind_pattern(init.pattern, false);
                    let collect_slot_name =
                        |pat_id: PatternId,
                         frames: &[Frame],
                         out: &mut Vec<(String, DefinitionId)>| {
                            let pat = match &self.ast.pattern(pat_id).value {
                                Pattern::Typed { pattern, .. } => &self.ast.pattern(*pattern).value,
                                other => other,
                            };
                            match pat {
                                Pattern::Binding(_, name) => {
                                    if let Some(&def) =
                                        frames.last().and_then(|f| f.bound.get(&name.value))
                                    {
                                        out.push((name.value.clone(), def));
                                    }
                                }
                                Pattern::RangeBind { lo, hi, .. } => {
                                    for n in [lo, hi] {
                                        if let Some(&def) =
                                            frames.last().and_then(|f| f.bound.get(&n.value))
                                        {
                                            out.push((n.value.clone(), def));
                                        }
                                    }
                                }
                                _ => {}
                            }
                        };
                    collect_slot_name(init.pattern, &self.frames, &mut slot_names);
                }
                self.hoist(&spec.helpers);
                for &helper in &spec.helpers {
                    self.statement(helper);
                }
                for inv in &spec.invariants {
                    match &inv.kind {
                        lang_syntax::syntax::WhereProofKind::Entry(pred)
                        | lang_syntax::syntax::WhereProofKind::Exit(pred) => {
                            self.refinement_pred(pred, false);
                        }
                        lang_syntax::syntax::WhereProofKind::Recur(measures) => {
                            for &m in measures {
                                self.expr(m);
                            }
                        }
                    }
                }
                let prev_top = std::mem::replace(&mut self.fn_top_block, false);
                self.recurs.push(super::LoopTarget::Loop(slot_names));
                self.expr(*body);
                self.recurs.pop();
                self.fn_top_block = prev_top;
                self.check_recur_tail(*body, true);
                if let Some(exit) = exit {
                    self.expr(*exit);
                }
                self.frames.pop();
            }
            Expr::RecurJump { args } => {
                match self.recurs.last().cloned() {
                    None => {
                        self.report(
                            Code::E0707,
                            node.span,
                            "'recur(...)' has no enclosing 'loop'",
                        );
                    }
                    Some(super::LoopTarget::Per) => {
                        self.errors.push(
                            Diagnostic::error(
                                Code::E0707,
                                node.span,
                                "'recur(...)' is only valid inside a 'loop'",
                            )
                            .with_help(
                                "use 'onward' (or let the body finish) to advance a 'per' loop",
                            ),
                        );
                    }
                    Some(super::LoopTarget::Loop(slots)) => {
                        if args.iter().any(|a| a.name.is_some()) {
                            let passed: HashSet<&str> = args
                                .iter()
                                .filter_map(|a| a.name.as_ref().map(|n| n.value.as_str()))
                                .collect();
                            for (slot_name, slot_def) in &slots {
                                if !passed.contains(slot_name.as_str()) {
                                    let current = self
                                        .frames
                                        .iter()
                                        .rev()
                                        .find_map(|f| f.bound.get(slot_name).copied());
                                    if current.is_some_and(|def| def != *slot_def) {
                                        self.report(
                                            Code::E0203,
                                            node.span,
                                            format!(
                                                "omitted loop state binding '{slot_name}' is shadowed in this scope; pass '{slot_name}: ...' explicitly"
                                            ),
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
                for arg in args {
                    self.recur_arg_expr(arg.value);
                }
            }
            Expr::Match { arms, value, .. } => {
                self.expr(*value);
                for contract in self.ast.arm_contracts(*value) {
                    self.ty(contract.subject);
                    self.ty(contract.result);
                }
                self.walk_match_arms(arms);
            }
            Expr::GuardMatch { arms, .. } => {
                for arm in arms {
                    match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(body) => self.expr(*body),
                        lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                            self.condition(condition, *body);
                        }
                    }
                }
            }
            Expr::Closure {
                params,
                obligations,
                body,
            } => {
                let recurs = std::mem::take(&mut self.recurs);
                let prev_fn = self.current_fn.take();
                self.in_tail_jump_barrier += 1;
                self.funcs += 1;
                self.frames.push(Frame::default());
                for parameter in params {
                    self.parameter(parameter);
                    if let Some(pattern) = parameter.pattern {
                        self.bind_pattern(pattern, false);
                    } else if let Some(name) = &parameter.name {
                        self.declare(name, DefinitionKind::Local, None, false);
                    }
                }
                self.obligations(obligations);
                self.expr(*body);
                self.frames.pop();
                self.funcs -= 1;
                self.in_tail_jump_barrier -= 1;
                self.current_fn = prev_fn;
                self.recurs = recurs;
            }
            Expr::Accessor(path) => {
                for (_, step) in path {
                    if let lang_syntax::syntax::AccessorStep::Member(member) = step {
                        self.member(member);
                    }
                }
            }
            Expr::Transfer { kind, value } => {
                match kind {
                    Transfer::Return => {
                        if self.funcs == 0 {
                            self.report(Code::E0707, node.span, "control transfer has no target");
                        }
                    }
                    Transfer::Leave => {
                        if self.recurs.is_empty() {
                            self.report(
                                Code::E0707,
                                node.span,
                                "'leave' is only valid inside a 'per' or 'loop'",
                            );
                        }
                    }
                    Transfer::Onward => match self.recurs.last() {
                        Some(super::LoopTarget::Per) => {}
                        Some(super::LoopTarget::Loop(_)) => {
                            self.errors.push(
                                Diagnostic::error(
                                    Code::E0707,
                                    node.span,
                                    "'onward' is only valid inside a 'per' loop",
                                )
                                .with_help("use 'recur(...)' to advance a 'loop'"),
                            );
                        }
                        None => {
                            self.report(
                                Code::E0707,
                                node.span,
                                "'onward' is only valid inside a 'per' loop",
                            );
                        }
                    },
                }
                if let Some(value) = value {
                    self.expr(*value);
                }
            }
            Expr::TailJump { target, args } => {
                self.path(target);
                for arg in args {
                    self.expr(arg.value);
                }
                let Some(cur_fn) = self.current_fn else {
                    self.report(
                        Code::E0711,
                        node.span,
                        "'return recur' requires an enclosing named function",
                    );
                    return;
                };
                if self.in_tail_jump_barrier > 0 {
                    self.report(
                        Code::E0711,
                        node.span,
                        "'return recur' is not allowed inside closures, 'defer', 'derive', 'with', 'meta fn', or 'with fn'",
                    );
                    return;
                }
                let Some(target_id) = self.definition_at(target.span) else {
                    return;
                };
                let target_def = self.program.definition(target_id);
                let target_is_regular_fn = target_def.kind == DefinitionKind::Function
                    && !self.program.is_decl_fn(target_id)
                    && self.program.operation_effect(target_id).is_none()
                    && target_def.stmt.is_some_and(|stmt| {
                        matches!(
                            &self.program.file(target_def.name.span.file).ast.stmt(stmt).value.kind,
                            StmtKind::Function(fun)
                                if !fun.is_meta && !fun.is_with && fun.body.is_some()
                        )
                    });
                let cur_def = self.program.definition(cur_fn);
                let same_module_top_level = self.program.is_module_level_fn(cur_fn)
                    && self.program.is_module_level_fn(target_id)
                    && cur_def.name.span.file == target_def.name.span.file;
                let allowed_target = target_is_regular_fn
                    && (target_id == cur_fn
                        || self.current_where_siblings.contains(&target_id)
                        || same_module_top_level);
                if !allowed_target {
                    self.report(
                        Code::E0711,
                        target.span,
                        "'return recur' target must be the enclosing function, a sibling 'where' function, or a top-level function in the same module",
                    );
                }
            }
            Expr::Macro(_) if self.program.pending_invocation(node.span) => {}
            Expr::Macro(call) if self.program.file(node.span.file).probing_template_inputs() => {
                if let Some(locals) = self.static_blocks.remove(&node.span) {
                    self.block(&locals, &[]);
                }
                if let lang_syntax::macro_syntax::MacroExpression::Call(call) = call.as_ref() {
                    for input in &call.arguments {
                        self.expr(input.argument.value);
                    }
                }
            }
            Expr::Macro(_) if !self.program.file(node.span.file).expansion_failed => self.report(
                Code::E0810,
                node.span,
                "a quotation must be consumed during static generation",
            ),
            Expr::Macro(_) => {}
            Expr::Literal(_) | Expr::Unit | Expr::Hole => {}
        }
    }

    fn recur_arg_expr(&mut self, id: ExprId) {
        self.expr(id);
    }

    fn check_recur_tail(&mut self, id: ExprId, in_tail: bool) {
        use lang_syntax::visit::{AstVisitor, walk_expr};

        struct RecurTailChecker<'a> {
            errors: &'a mut Vec<Diagnostic>,
            in_tail: bool,
        }

        impl<'ast> AstVisitor<'ast> for RecurTailChecker<'_> {
            fn visit_ty(&mut self, _ast: &'ast Ast, _id: TypeId) {}
            fn visit_pattern(&mut self, _ast: &'ast Ast, _id: PatternId) {}

            fn visit_stmt_list(&mut self, ast: &'ast Ast, stmts: &'ast [StmtId]) {
                let mut ctl_active = false;
                let last_idx = stmts.len().saturating_sub(1);
                for (idx, &stmt_id) in stmts.iter().enumerate() {
                    let is_last = idx == last_idx;
                    let tail_here = self.in_tail && !ctl_active;
                    match &ast.stmt(stmt_id).value.kind {
                        StmtKind::With(handlers) => {
                            for handler in handlers {
                                self.visit_non_tail(ast, handler.value);
                                if handler.is_ctl {
                                    ctl_active = true;
                                }
                            }
                        }
                        StmtKind::WithCall { call, .. } => {
                            self.visit_non_tail(ast, *call);
                        }
                        StmtKind::Defer { .. } => {
                            // `defer` is already a barrier (`recurs == 0` emitted E0707), don't double-report.
                        }
                        StmtKind::Binding(binding) => {
                            if let Some(v) = binding.value {
                                self.visit_non_tail(ast, v);
                            }
                            if let Some(fb) = binding.fallback {
                                self.visit_with_tail(ast, fb, tail_here);
                            }
                        }
                        StmtKind::Expr(expr) => {
                            if is_last {
                                self.visit_with_tail(ast, *expr, tail_here);
                            } else if tail_here
                                && let Expr::If {
                                    condition,
                                    yes,
                                    no: None,
                                    ..
                                } = &ast.expr(*expr).value
                            {
                                self.visit_condition_non_tail(ast, condition);
                                self.visit_with_tail(ast, *yes, true);
                            } else {
                                self.visit_non_tail(ast, *expr);
                            }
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
                        | StmtKind::Error => {}
                    }
                }
            }

            fn visit_expr(&mut self, ast: &'ast Ast, id: ExprId) {
                let node = ast.expr(id);
                let tail = self.in_tail;
                match &node.value {
                    Expr::RecurJump { args } => {
                        if !tail {
                            self.errors.push(Diagnostic::error(
                                Code::E0707,
                                node.span,
                                "recur(...) is only allowed in tail position of its enclosing recur loop",
                            ));
                        }
                        for arg in args {
                            self.visit_non_tail(ast, arg.value);
                        }
                    }
                    Expr::TailJump { args, .. } => {
                        for arg in args {
                            self.visit_non_tail(ast, arg.value);
                        }
                    }
                    Expr::Per {
                        is_meta,
                        source,
                        state,
                        body,
                        exit,
                        ..
                    } => {
                        self.visit_non_tail(ast, *source);
                        if let Some(st) = state {
                            self.visit_non_tail(ast, st.value);
                        }
                        if *is_meta {
                            self.visit_non_tail(ast, *body);
                        } else if let Some(exit) = exit {
                            self.visit_with_tail(ast, *exit, tail);
                        }
                    }
                    Expr::Loop {
                        inits,
                        body: _,
                        exit,
                        ..
                    } => {
                        for init in inits {
                            self.visit_non_tail(ast, init.value);
                        }
                        if let Some(exit) = exit {
                            self.visit_with_tail(ast, *exit, tail);
                        }
                        // Inner `Loop` validates its own body.
                    }
                    Expr::Block {
                        statements,
                        helpers,
                    } => {
                        self.visit_stmt_list(ast, statements);
                        self.visit_helpers_non_tail(ast, helpers);
                    }
                    Expr::If {
                        condition, yes, no, ..
                    } => {
                        self.visit_condition_non_tail(ast, condition);
                        self.visit_with_tail(ast, *yes, tail);
                        if let Some(no) = no {
                            self.visit_with_tail(ast, *no, tail);
                        }
                    }
                    Expr::Match { value, arms, .. } => {
                        self.visit_non_tail(ast, *value);
                        self.visit_match_arms_tail(ast, arms, tail);
                    }
                    Expr::GuardMatch { arms, .. } => {
                        for arm in arms {
                            match arm {
                                lang_syntax::syntax::GuardArm::Wildcard(body) => {
                                    self.visit_with_tail(ast, *body, tail);
                                }
                                lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                                    self.visit_condition_non_tail(ast, condition);
                                    self.visit_with_tail(ast, *body, tail);
                                }
                            }
                        }
                    }
                    Expr::Closure { .. } | Expr::Meta(_) | Expr::Quote(_) => {}
                    _ => {
                        let prev = std::mem::replace(&mut self.in_tail, false);
                        walk_expr(self, ast, id);
                        self.in_tail = prev;
                    }
                }
            }
        }

        impl RecurTailChecker<'_> {
            fn visit_with_tail(&mut self, ast: &Ast, id: ExprId, tail: bool) {
                let prev = std::mem::replace(&mut self.in_tail, tail);
                self.visit_expr(ast, id);
                self.in_tail = prev;
            }

            fn visit_non_tail(&mut self, ast: &Ast, id: ExprId) {
                self.visit_with_tail(ast, id, false);
            }

            fn visit_condition_non_tail(&mut self, ast: &Ast, cond: &Condition) {
                for item in &cond.items {
                    match item {
                        lang_syntax::syntax::ConditionItem::Expr(expr)
                        | lang_syntax::syntax::ConditionItem::Let { value: expr, .. } => {
                            self.visit_non_tail(ast, *expr);
                        }
                    }
                }
            }

            fn visit_match_arms_tail(
                &mut self,
                ast: &Ast,
                arms: &[lang_syntax::syntax::MatchArm],
                tail: bool,
            ) {
                for arm in arms {
                    match arm {
                        lang_syntax::syntax::MatchArm::Case { guard, body, .. } => {
                            if let Some(g) = guard {
                                self.visit_condition_non_tail(ast, g);
                            }
                            self.visit_with_tail(ast, *body, tail);
                        }
                        lang_syntax::syntax::MatchArm::Expansion(
                            lang_syntax::syntax::TemplateExpansion::Each {
                                source,
                                items: arms,
                                ..
                            },
                        ) => {
                            self.visit_non_tail(ast, *source);
                            self.visit_match_arms_tail(ast, arms, tail);
                        }
                        lang_syntax::syntax::MatchArm::Expansion(
                            lang_syntax::syntax::TemplateExpansion::Select {
                                condition,
                                yes,
                                no,
                                ..
                            },
                        ) => {
                            self.visit_condition_non_tail(ast, condition);
                            self.visit_match_arms_tail(ast, yes, tail);
                            self.visit_match_arms_tail(ast, no, tail);
                        }
                    }
                }
            }

            fn visit_helpers_non_tail(&mut self, ast: &Ast, helpers: &[StmtId]) {
                for &helper in helpers {
                    if let StmtKind::Binding(binding) = &ast.stmt(helper).value.kind {
                        if let Some(v) = binding.value {
                            self.visit_non_tail(ast, v);
                        }
                        if let Some(fb) = binding.fallback {
                            self.visit_non_tail(ast, fb);
                        }
                    }
                }
            }
        }

        let mut checker = RecurTailChecker {
            errors: self.errors,
            in_tail,
        };
        checker.visit_expr(self.ast, id);
    }

    fn walk_match_arms(&mut self, arms: &[lang_syntax::syntax::MatchArm]) {
        for arm in arms {
            match arm {
                lang_syntax::syntax::MatchArm::Case {
                    pattern,
                    guard,
                    body,
                } => {
                    self.frames.push(Frame::default());
                    self.bind_pattern(*pattern, false);
                    if let Some(guard) = guard {
                        self.condition_items(guard);
                    }
                    self.expr(*body);
                    self.frames.pop();
                }
                lang_syntax::syntax::MatchArm::Expansion(
                    lang_syntax::syntax::TemplateExpansion::Each {
                        pattern,
                        source,
                        items: arms,
                        ..
                    },
                ) => {
                    self.expr(*source);
                    self.frames.push(Frame::default());
                    self.bind_pattern(*pattern, false);
                    self.walk_match_arms(arms);
                    self.frames.pop();
                }
                lang_syntax::syntax::MatchArm::Expansion(
                    lang_syntax::syntax::TemplateExpansion::Select {
                        condition, yes, no, ..
                    },
                ) => {
                    self.frames.push(Frame::default());
                    self.condition_items(condition);
                    self.walk_match_arms(yes);
                    self.frames.pop();
                    self.walk_match_arms(no);
                }
            }
        }
    }

    pub(super) fn condition_items(&mut self, condition: &Condition) {
        for item in &condition.items {
            match item {
                lang_syntax::syntax::ConditionItem::Expr(expr) => self.expr(*expr),
                lang_syntax::syntax::ConditionItem::Let { value, pattern, .. } => {
                    self.expr(*value);
                    self.bind_pattern(*pattern, false);
                }
            }
        }
    }

    pub(super) fn condition(&mut self, condition: &Condition, body: ExprId) {
        self.frames.push(Frame::default());
        self.condition_items(condition);
        self.expr(body);
        self.frames.pop();
    }

    pub(super) fn member(&mut self, member: &Member) {
        if let Member::Computed(expr) = member {
            self.expr(*expr);
        }
    }
}
