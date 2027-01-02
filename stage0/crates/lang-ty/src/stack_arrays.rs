//! Shared static analysis for true stack-allocated fixed-size scalar arrays
//! (`Instruction::StackArrayInit`), computed once in `lang-access` and consumed by `lang-mir`
//! via `LoweringPlan`.

use std::collections::{BTreeMap, HashMap, HashSet};

use lang_hir::{DefinitionId, Intrinsic, Resolution};
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{
    Ast, Condition, ConditionItem, Expr, ExprId, GuardArm, Mode, Pattern, StmtId, StmtKind,
};

use crate::{Ty, TypedProgram, Value};

/// Maximum compile-time element count eligible for stack-slot array allocation (`[N]T`).
pub const MAX_STACK_ARRAY_LEN: usize = 8192;

/// Non-escaping, fixed-length compile-time scalar arrays eligible for pure stack-slot allocation
/// (`Instruction::StackArrayInit` — zero GC, zero `malloc`, zero `free`).
#[derive(Clone, Debug, Default)]
pub struct StackArrays {
    /// Maps a qualifying literal, comprehension or static join to its element count.
    pub init_len: HashMap<Span, usize>,
}

/// Optional interprocedural access-summary hints fed from `lang-access` into `StackArrays`
/// computation (`compute_stack_arrays_with_summaries`).
#[derive(Clone, Debug, Default)]
pub struct StackArraySummaryHints {
    /// `(fn_def_id, param_idx)` proved non-escaping by `lang-access::Summary` (never retained,
    /// returned, stored, captured, or passed to escaping callbacks).
    pub non_escaping_params: HashSet<(DefinitionId, usize)>,
    /// `(fn_def_id, param_idx)` whose body (transitively) performs a resizing array operation
    /// (`Array::push`/`pop`/`clear`/`truncate`/etc.) and therefore must not receive a fixed-size
    /// `StackArrayInit` via `mut`.
    pub resizing_mut_params: HashSet<(DefinitionId, usize)>,
}

impl TypedProgram {
    /// Computes all fixed-size non-escaping stack-slot scalar arrays across the program
    /// (including embedded stdlib modules such as `std/crypto` and `std/sys`).
    pub fn compute_stack_arrays(&self) -> StackArrays {
        self.compute_stack_arrays_with_summaries(&StackArraySummaryHints::default())
    }

    /// Computes stack-slot scalar arrays enriched with interprocedural `lang-access` summary
    /// non-escape and non-resizing facts.
    pub fn compute_stack_arrays_with_summaries(
        &self,
        hints: &StackArraySummaryHints,
    ) -> StackArrays {
        let mut out = StackArrays::default();
        for file in self.hir.files() {
            self.scan_stmts_for_stack_arrays(file.id, &file.ast.items, hints, &mut out);
        }
        out
    }

    fn scan_stmts_for_stack_arrays(
        &self,
        file: FileId,
        stmts: &[StmtId],
        hints: &StackArraySummaryHints,
        out: &mut StackArrays,
    ) {
        let ast = &self.hir.file(file).ast;
        for (idx, &stmt_id) in stmts.iter().enumerate() {
            let stmt = &ast.stmt(stmt_id).value;
            match &stmt.kind {
                StmtKind::Function(func) => {
                    if let Some(body) = func.body {
                        self.scan_expr_for_stack_arrays(file, body, hints, out);
                    }
                }
                StmtKind::Sub { items, .. } => {
                    self.scan_stmts_for_stack_arrays(file, items, hints, out);
                }
                StmtKind::Binding(binding) => {
                    if let Some(val) = binding.value {
                        self.scan_expr_for_stack_arrays(file, val, hints, out);
                        if !binding.is_meta
                            && binding.fallback.is_none()
                            && !binding.storage.variable
                            && binding.storage.slot_path.is_none()
                            && binding.storage.slot_expr.is_none()
                            && binding.storage.mode_path.is_none()
                            && let Pattern::Binding(pat_storage, name) =
                                &ast.pattern(binding.pattern).value
                            && !pat_storage.variable
                            && let Some(def_id) = self.hir.def_by_name_span(name.span)
                            && let Some(const_len) = self.stack_array_init_len(ast, def_id, val)
                        {
                            let rest = stmts.get(idx + 1..).unwrap_or_default();
                            if self.binding_stays_local_in_block(ast, def_id, rest, hints) {
                                out.init_len.insert(ast.expr(val).span, const_len);
                            }
                        }
                    }
                    if let Some(fb) = binding.fallback {
                        self.scan_expr_for_stack_arrays(file, fb, hints, out);
                    }
                }
                StmtKind::Defer { body, .. } | StmtKind::Expr(body) => {
                    self.scan_expr_for_stack_arrays(file, *body, hints, out);
                }
                StmtKind::With(handlers) => {
                    for handler in handlers {
                        self.scan_expr_for_stack_arrays(file, handler.value, hints, out);
                    }
                }
                StmtKind::WithCall { call, .. } => {
                    self.scan_expr_for_stack_arrays(file, *call, hints, out);
                }
                StmtKind::ForeignUse { .. }
                | StmtKind::Type(_)
                | StmtKind::Effect { .. }
                | StmtKind::EffectAlias { .. }
                | StmtKind::ModuleForbids(_)
                | StmtKind::Import(_)
                | StmtKind::Macro(_)
                | StmtKind::Error => {}
            }
        }
    }

    fn scan_expr_for_stack_arrays(
        &self,
        file: FileId,
        expr_id: ExprId,
        hints: &StackArraySummaryHints,
        out: &mut StackArrays,
    ) {
        let ast = &self.hir.file(file).ast;
        match &ast.expr(expr_id).value {
            Expr::Block { statements, .. } => {
                self.scan_stmts_for_stack_arrays(file, statements, hints, out);
            }
            Expr::Closure { body, .. } => {
                self.scan_expr_for_stack_arrays(file, *body, hints, out);
            }
            Expr::Derive { base, body, .. } => {
                self.scan_expr_for_stack_arrays(file, *base, hints, out);
                self.scan_expr_for_stack_arrays(file, *body, hints, out);
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                self.scan_condition_for_stack_arrays(file, condition, hints, out);
                self.scan_expr_for_stack_arrays(file, *yes, hints, out);
                if let Some(n) = no {
                    self.scan_expr_for_stack_arrays(file, *n, hints, out);
                }
            }
            Expr::Match { value, arms, .. } => {
                self.scan_expr_for_stack_arrays(file, *value, hints, out);
                for arm in arms {
                    arm.for_each_expr(&mut |e| {
                        self.scan_expr_for_stack_arrays(file, e, hints, out);
                    });
                }
            }
            Expr::GuardMatch { arms, .. } => {
                for arm in arms {
                    match arm {
                        GuardArm::Wildcard(body) => {
                            self.scan_expr_for_stack_arrays(file, *body, hints, out);
                        }
                        GuardArm::Cond { condition, body } => {
                            self.scan_condition_for_stack_arrays(file, condition, hints, out);
                            self.scan_expr_for_stack_arrays(file, *body, hints, out);
                        }
                    }
                }
            }
            Expr::Per {
                source,
                state,
                body,
                exit,
                ..
            } => {
                self.scan_expr_for_stack_arrays(file, *source, hints, out);
                if let Some(st) = state {
                    self.scan_expr_for_stack_arrays(file, st.value, hints, out);
                }
                self.scan_expr_for_stack_arrays(file, *body, hints, out);
                if let Some(e) = exit {
                    self.scan_expr_for_stack_arrays(file, *e, hints, out);
                }
            }
            Expr::Loop {
                inits, body, exit, ..
            } => {
                for init in inits {
                    self.scan_expr_for_stack_arrays(file, init.value, hints, out);
                }
                self.scan_expr_for_stack_arrays(file, *body, hints, out);
                if let Some(e) = exit {
                    self.scan_expr_for_stack_arrays(file, *e, hints, out);
                }
            }
            Expr::Call { callee, args } => {
                self.scan_expr_for_stack_arrays(file, *callee, hints, out);
                for a in args {
                    self.scan_expr_for_stack_arrays(file, a.value, hints, out);
                }
            }
            Expr::Pipeline { value, target, .. } => {
                self.scan_expr_for_stack_arrays(file, *value, hints, out);
                self.scan_expr_for_stack_arrays(file, *target, hints, out);
            }
            Expr::Binary { left, right, .. } => {
                self.scan_expr_for_stack_arrays(file, *left, hints, out);
                self.scan_expr_for_stack_arrays(file, *right, hints, out);
            }
            Expr::Unary { value, .. }
            | Expr::Cast { value, .. }
            | Expr::Raw { base: value, .. } => {
                self.scan_expr_for_stack_arrays(file, *value, hints, out);
            }
            Expr::Transfer { value: Some(v), .. } => {
                self.scan_expr_for_stack_arrays(file, *v, hints, out);
            }
            Expr::Array(items) | Expr::Tuple(items) => {
                for &it in items {
                    self.scan_expr_for_stack_arrays(file, it, hints, out);
                }
            }
            Expr::ArrayComp { source, body, .. } => {
                self.scan_expr_for_stack_arrays(file, *source, hints, out);
                self.scan_expr_for_stack_arrays(file, *body, hints, out);
            }
            Expr::Record { fields, spread, .. } => {
                for f in fields {
                    if let Some(v) = f.explicit_value() {
                        self.scan_expr_for_stack_arrays(file, v, hints, out);
                    }
                }
                if let Some(s) = spread {
                    self.scan_expr_for_stack_arrays(file, *s, hints, out);
                }
            }
            Expr::Index { base, index, .. } => {
                self.scan_expr_for_stack_arrays(file, *base, hints, out);
                self.scan_expr_for_stack_arrays(file, *index, hints, out);
            }
            Expr::Wrap { args, .. } | Expr::TailJump { args, .. } => {
                for a in args {
                    self.scan_expr_for_stack_arrays(file, a.value, hints, out);
                }
            }
            Expr::RecurJump { args } => {
                for a in args {
                    self.scan_expr_for_stack_arrays(file, a.value, hints, out);
                }
            }
            _ => {}
        }
    }

    fn scan_condition_for_stack_arrays(
        &self,
        file: FileId,
        condition: &Condition,
        hints: &StackArraySummaryHints,
        out: &mut StackArrays,
    ) {
        for item in &condition.items {
            match item {
                ConditionItem::Expr(e) | ConditionItem::Let { value: e, .. } => {
                    self.scan_expr_for_stack_arrays(file, *e, hints, out);
                }
            }
        }
    }

    fn const_int_expr(&self, ast: &Ast, expr_id: ExprId) -> Option<i128> {
        let node = ast.expr(expr_id);
        if let Expr::Literal(lit) = &node.value
            && lit.kind == lang_syntax::syntax::LiteralKind::Int
        {
            let clean = lit.text.replace('_', "");
            if let Some(hex) = clean
                .strip_prefix("0x")
                .or_else(|| clean.strip_prefix("0X"))
            {
                return i128::from_str_radix(hex, 16).ok();
            }
            if let Some(bin) = clean
                .strip_prefix("0b")
                .or_else(|| clean.strip_prefix("0B"))
            {
                return i128::from_str_radix(bin, 2).ok();
            }
            if let Some(oct) = clean
                .strip_prefix("0o")
                .or_else(|| clean.strip_prefix("0O"))
            {
                return i128::from_str_radix(oct, 8).ok();
            }
            return clean.parse::<i128>().ok();
        }
        if let Some(&(lo, hi)) = self.proofs.expr_int_bounds.get(&node.span)
            && lo == hi
        {
            return Some(lo);
        }
        let empty_s = BTreeMap::new();
        let empty_t = BTreeMap::new();
        if let Ok(Some(Value::Int(n))) = self.static_value(node.span, &empty_s, &empty_t) {
            return num_traits::ToPrimitive::to_i128(&n);
        }
        None
    }

    fn stack_array_init_len(
        &self,
        ast: &Ast,
        def_id: DefinitionId,
        expr_id: ExprId,
    ) -> Option<usize> {
        let node = ast.expr(expr_id);
        let const_len = match &node.value {
            Expr::Array(items) => items.len(),
            Expr::Call { .. } | Expr::Pipeline { .. }
                if let Some(join) = self.effects.joins.get(&node.span)
                    && join.worker.is_none()
                    && join.shape == crate::JoinShape::Array =>
            {
                join.origins.as_ref()?.len()
            }
            Expr::ArrayComp { source, .. } => {
                let Expr::Range {
                    start: Some(lo_e),
                    end: Some(hi_e),
                    inclusive,
                } = &ast.expr(*source).value
                else {
                    return None;
                };
                let lo = self.const_int_expr(ast, *lo_e)?;
                let hi = self.const_int_expr(ast, *hi_e)?;
                let diff = if *inclusive { hi - lo + 1 } else { hi - lo };
                if diff < 0 {
                    0
                } else {
                    usize::try_from(diff).ok()?
                }
            }
            _ => return None,
        };
        if const_len > MAX_STACK_ARRAY_LEN {
            return None;
        }
        let check_ty = |ty: &Ty| match ty.base_ty() {
            Ty::Array(elem) => self.is_immediate_nogc_scalar(&elem.ty),
            _ => false,
        };
        let scalar_elem = self.bindings.get(&def_id).is_some_and(check_ty)
            || self.types.get(&node.span).is_some_and(check_ty);
        scalar_elem.then_some(const_len)
    }

    fn expr_alias_def(&self, ast: &Ast, expr_id: ExprId) -> Option<DefinitionId> {
        let Expr::Path(path) = &ast.expr(expr_id).value else {
            return None;
        };
        self.hir.resolve(path.span).and_then(Resolution::definition)
    }

    fn binding_stays_local_in_block(
        &self,
        ast: &Ast,
        root: DefinitionId,
        rest: &[StmtId],
        hints: &StackArraySummaryHints,
    ) -> bool {
        let mut aliases = HashSet::new();
        aliases.insert(root);
        self.stmts_stay_local(ast, rest, &mut aliases, true, hints)
    }

    fn stmts_stay_local(
        &self,
        ast: &Ast,
        stmts: &[StmtId],
        aliases: &mut HashSet<DefinitionId>,
        tail_escapes: bool,
        hints: &StackArraySummaryHints,
    ) -> bool {
        let last_idx = stmts.len().saturating_sub(1);
        for (idx, &stmt_id) in stmts.iter().enumerate() {
            let is_last = idx == last_idx;
            match &ast.stmt(stmt_id).value.kind {
                StmtKind::Binding(binding) => {
                    if let Some(val) = binding.value {
                        if !binding.storage.variable
                            && binding.fallback.is_none()
                            && let Pattern::Binding(pat_storage, name) =
                                &ast.pattern(binding.pattern).value
                            && !pat_storage.variable
                            && let Some(src_def) = self.expr_alias_def(ast, val)
                            && aliases.contains(&src_def)
                            && let Some(alias_def) = self.hir.def_by_name_span(name.span)
                        {
                            aliases.insert(alias_def);
                        } else if !self.expr_stays_local(ast, val, aliases, true, hints) {
                            return false;
                        }
                    }
                    if let Some(fb) = binding.fallback
                        && !self.expr_stays_local(ast, fb, aliases, false, hints)
                    {
                        return false;
                    }
                }
                StmtKind::Expr(expr) => {
                    let escapes = is_last && tail_escapes;
                    if !self.expr_stays_local(ast, *expr, aliases, escapes, hints) {
                        return false;
                    }
                }
                StmtKind::Defer { body, .. } => {
                    if !self.expr_stays_local(ast, *body, aliases, false, hints) {
                        return false;
                    }
                }
                StmtKind::With(handlers) => {
                    for handler in handlers {
                        if !self.expr_stays_local(ast, handler.value, aliases, true, hints) {
                            return false;
                        }
                    }
                }
                StmtKind::WithCall { call, .. } => {
                    if !self.expr_stays_local(ast, *call, aliases, true, hints) {
                        return false;
                    }
                }
                StmtKind::Function(_)
                | StmtKind::Sub { .. }
                | StmtKind::ForeignUse { .. }
                | StmtKind::Type(_)
                | StmtKind::Effect { .. }
                | StmtKind::EffectAlias { .. }
                | StmtKind::ModuleForbids(_)
                | StmtKind::Import(_)
                | StmtKind::Macro(_)
                | StmtKind::Error => {}
            }
        }
        true
    }

    fn expr_mentions_any(
        &self,
        ast: &Ast,
        expr_id: ExprId,
        aliases: &HashSet<DefinitionId>,
    ) -> bool {
        let span = ast.expr(expr_id).span;
        self.hir
            .references_within(span)
            .any(|(_, def_id)| aliases.contains(&def_id))
    }

    #[allow(clippy::too_many_arguments)]
    fn call_arg_safe_for_stack_array(
        &self,
        ast: &Ast,
        callee_expr: ExprId,
        arg_index: usize,
        arg_name: Option<&str>,
        arg_mode: Mode,
        arg_expr: ExprId,
        aliases: &HashSet<DefinitionId>,
        hints: &StackArraySummaryHints,
    ) -> bool {
        if arg_mode == Mode::Shared {
            return !self.expr_mentions_any(ast, arg_expr, aliases);
        }
        let (is_ref_or_mut, is_explicit_mut, inner) = match &ast.expr(arg_expr).value {
            Expr::Unary { op, value } if op.value == "ref" => (true, false, *value),
            Expr::Unary { op, value } if op.value == "mut" => (true, true, *value),
            Expr::Unary { op, value } if op.value == "^mut" => {
                return !self.expr_mentions_any(ast, *value, aliases);
            }
            _ => (
                matches!(arg_mode, Mode::Ref | Mode::Mut),
                arg_mode == Mode::Mut,
                arg_expr,
            ),
        };
        let Some(src_def) = self.expr_alias_def(ast, inner) else {
            return self.expr_stays_local(ast, arg_expr, aliases, true, hints);
        };
        if !aliases.contains(&src_def) {
            return true;
        }
        let callee_node = ast.expr(callee_expr);
        let callee_def = if let Expr::Path(path) = &callee_node.value {
            self.hir.resolve(path.span).and_then(Resolution::definition)
        } else {
            None
        };
        if let Some(def_id) = callee_def
            && let Some(intr) = self.hir.intrinsic(def_id)
        {
            // Fixed-size stack arrays support non-resizing intrinsics only (no `Array::push`/`pop`).
            return matches!(
                intr,
                Intrinsic::Len
                    | Intrinsic::ArraySwap
                    | Intrinsic::ArrayReverse
                    | Intrinsic::ArraySort
                    | Intrinsic::ArraySplitMut
                    | Intrinsic::SysBufSplitMut
                    | Intrinsic::SysArenaFixed
                    | Intrinsic::SysWriteBuf
                    | Intrinsic::SysReadBuf
                    | Intrinsic::SysFdOpen
                    | Intrinsic::SysFdIoctlBytes
                    | Intrinsic::SysMmapReadInto
                    | Intrinsic::SysMmapWriteFrom
                    | Intrinsic::SysFdReadAt
                    | Intrinsic::SysFdWriteAt
                    | Intrinsic::SysRandomFill
                    | Intrinsic::SysStrCopyBytes
                    | Intrinsic::SysFormatF64
                    | Intrinsic::SysFormatF32
                    | Intrinsic::BytesCopySlice
                    | Intrinsic::BytesFromSlice
                    | Intrinsic::BytesExtendSlice
            );
        }
        let callee_sig = match self.types.get(&callee_node.span) {
            Some(Ty::Callable(sig)) => Some(sig.as_ref()),
            _ => callee_def.and_then(|def_id| self.callables.get(&def_id).map(AsRef::as_ref)),
        };
        let Some(sig) = callee_sig else {
            return false;
        };
        let resolved_param_idx = arg_name
            .and_then(|name| {
                sig.parameters
                    .iter()
                    .position(|p| p.label.as_deref() == Some(name))
            })
            .unwrap_or(arg_index);
        let param_mode = sig
            .parameters
            .get(resolved_param_idx)
            .map_or(Mode::Plain, |p| p.mode);
        let is_mut_call = is_explicit_mut || param_mode == Mode::Mut;
        if is_mut_call
            && callee_def
                .is_some_and(|d| hints.resizing_mut_params.contains(&(d, resolved_param_idx)))
        {
            return false;
        }
        if callee_def.is_some_and(|d| hints.non_escaping_params.contains(&(d, resolved_param_idx)))
        {
            return true;
        }
        let retains_or_returns = !sig.return_contained.is_empty()
            || sig.has_shared_param()
            || matches!(sig.result.base_ty(), Ty::Callable(_));
        if retains_or_returns {
            return false;
        }
        let param_is_ref = param_mode == Mode::Ref;
        if is_ref_or_mut || param_is_ref {
            return !matches!(sig.result_mode, Mode::Ref | Mode::Shared | Mode::Via);
        }
        !sig.open_state
            && sig
                .parameters
                .iter()
                .all(|p| !matches!(p.mode, Mode::Mut | Mode::Shared))
            && self.is_immediate_nogc_scalar(&sig.result)
    }

    fn expr_stays_local(
        &self,
        ast: &Ast,
        expr_id: ExprId,
        aliases: &HashSet<DefinitionId>,
        value_escapes: bool,
        hints: &StackArraySummaryHints,
    ) -> bool {
        let node = ast.expr(expr_id);
        if let Some(join) = self.effects.joins.get(&node.span)
            && join.worker.is_none()
            && let Some(items) = &join.literal
        {
            // Inline fork environments cannot outlive the join, but a
            // branch may still return or retain an array it captures.
            return items.iter().all(|item| {
                let expr = match &ast.expr(item.value).value {
                    Expr::Closure { body, .. } => *body,
                    _ => item.value,
                };
                self.expr_stays_local(ast, expr, aliases, true, hints)
            });
        }
        match &node.value {
            Expr::Path(path) => {
                if let Some(def_id) = self.hir.resolve(path.span).and_then(Resolution::definition)
                    && aliases.contains(&def_id)
                {
                    return !value_escapes;
                }
                true
            }
            Expr::Index { base, index, safe } => {
                if matches!(ast.expr(*index).value, Expr::Range { .. }) || *safe {
                    return !self.expr_mentions_any(ast, *base, aliases)
                        && self.expr_stays_local(ast, *index, aliases, true, hints);
                }
                let base_ok = if let Some(d) = self.expr_alias_def(ast, *base)
                    && aliases.contains(&d)
                {
                    true
                } else {
                    self.expr_stays_local(ast, *base, aliases, true, hints)
                };
                base_ok && self.expr_stays_local(ast, *index, aliases, true, hints)
            }
            Expr::Binary { op, left, right } if op.value == "=" => {
                let left_ok = match &ast.expr(*left).value {
                    Expr::Index {
                        base,
                        index,
                        safe: false,
                    } if !matches!(ast.expr(*index).value, Expr::Range { .. }) => {
                        let b_ok = self
                            .expr_alias_def(ast, *base)
                            .is_some_and(|d| aliases.contains(&d))
                            || self.expr_stays_local(ast, *base, aliases, true, hints);
                        b_ok && self.expr_stays_local(ast, *index, aliases, true, hints)
                    }
                    _ => self.expr_stays_local(ast, *left, aliases, true, hints),
                };
                left_ok && self.expr_stays_local(ast, *right, aliases, true, hints)
            }
            Expr::Binary { left, right, .. } => {
                self.expr_stays_local(ast, *left, aliases, true, hints)
                    && self.expr_stays_local(ast, *right, aliases, true, hints)
            }
            Expr::Call { callee, args } => {
                if !self.expr_stays_local(ast, *callee, aliases, true, hints) {
                    return false;
                }
                for (arg_index, arg) in args.iter().enumerate() {
                    if !self.call_arg_safe_for_stack_array(
                        ast,
                        *callee,
                        self.named_call_arguments
                            .get(&node.span)
                            .and_then(|args| args.iter().position(|&e| e == Some(arg.value)))
                            .unwrap_or(arg_index),
                        arg.name.as_ref().map(|n| n.value.as_str()),
                        arg.mode,
                        arg.value,
                        aliases,
                        hints,
                    ) {
                        return false;
                    }
                }
                true
            }
            Expr::Pipeline {
                value,
                mode,
                target,
                ..
            } => match &ast.expr(*target).value {
                Expr::Call { callee, args } => {
                    if !self.expr_stays_local(ast, *callee, aliases, true, hints) {
                        return false;
                    }
                    if !self.call_arg_safe_for_stack_array(
                        ast, *callee, 0, None, *mode, *value, aliases, hints,
                    ) {
                        return false;
                    }
                    for (idx, arg) in args.iter().enumerate() {
                        if !self.call_arg_safe_for_stack_array(
                            ast,
                            *callee,
                            self.named_call_arguments
                                .get(&node.span)
                                .and_then(|args| args.iter().position(|&e| e == Some(arg.value)))
                                .unwrap_or(idx + 1),
                            arg.name.as_ref().map(|n| n.value.as_str()),
                            arg.mode,
                            arg.value,
                            aliases,
                            hints,
                        ) {
                            return false;
                        }
                    }
                    true
                }
                _ => self.call_arg_safe_for_stack_array(
                    ast, *target, 0, None, *mode, *value, aliases, hints,
                ),
            },
            Expr::Block { statements, .. } => {
                let mut inner_aliases = aliases.clone();
                self.stmts_stay_local(ast, statements, &mut inner_aliases, value_escapes, hints)
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                for item in &condition.items {
                    let e = match item {
                        ConditionItem::Expr(e) | ConditionItem::Let { value: e, .. } => *e,
                    };
                    if !self.expr_stays_local(ast, e, aliases, true, hints) {
                        return false;
                    }
                }
                self.expr_stays_local(ast, *yes, aliases, value_escapes, hints)
                    && no.is_none_or(|n| {
                        self.expr_stays_local(ast, n, aliases, value_escapes, hints)
                    })
            }
            Expr::Match { value, arms, .. } => {
                if !self.expr_stays_local(ast, *value, aliases, true, hints) {
                    return false;
                }
                arms.iter().all(|arm| {
                    !arm.any_case(&mut |_, guard, body| {
                        let guard_bad = guard.is_some_and(|cond| {
                            cond.items.iter().any(|item| {
                                let e = match item {
                                    ConditionItem::Expr(e)
                                    | ConditionItem::Let { value: e, .. } => *e,
                                };
                                !self.expr_stays_local(ast, e, aliases, true, hints)
                            })
                        });
                        guard_bad
                            || !self.expr_stays_local(ast, body, aliases, value_escapes, hints)
                    })
                })
            }
            Expr::GuardMatch { arms, .. } => arms.iter().all(|arm| match arm {
                GuardArm::Wildcard(body) => {
                    self.expr_stays_local(ast, *body, aliases, value_escapes, hints)
                }
                GuardArm::Cond { condition, body } => {
                    condition.items.iter().all(|item| {
                        let e = match item {
                            ConditionItem::Expr(e) | ConditionItem::Let { value: e, .. } => *e,
                        };
                        self.expr_stays_local(ast, e, aliases, true, hints)
                    }) && self.expr_stays_local(ast, *body, aliases, value_escapes, hints)
                }
            }),
            Expr::Per {
                source,
                state,
                body,
                exit,
                ..
            } => {
                let source_ok = self
                    .expr_alias_def(ast, *source)
                    .is_some_and(|d| aliases.contains(&d))
                    || self.expr_stays_local(ast, *source, aliases, true, hints);
                let state_ok = state
                    .as_deref()
                    .is_none_or(|st| self.expr_stays_local(ast, st.value, aliases, true, hints));
                let body_escapes = if state.is_some() {
                    value_escapes
                } else {
                    false
                };
                source_ok
                    && state_ok
                    && self.expr_stays_local(ast, *body, aliases, body_escapes, hints)
                    && exit.is_none_or(|e| {
                        self.expr_stays_local(ast, e, aliases, value_escapes, hints)
                    })
            }
            Expr::Loop {
                inits, body, exit, ..
            } => {
                inits
                    .iter()
                    .all(|init| self.expr_stays_local(ast, init.value, aliases, true, hints))
                    && self.expr_stays_local(ast, *body, aliases, value_escapes, hints)
                    && exit.is_none_or(|e| {
                        self.expr_stays_local(ast, e, aliases, value_escapes, hints)
                    })
            }
            Expr::Transfer { value, .. } => {
                value.is_none_or(|v| self.expr_stays_local(ast, v, aliases, true, hints))
            }
            Expr::Unary { value, .. }
            | Expr::Cast { value, .. }
            | Expr::Raw { base: value, .. } => {
                self.expr_stays_local(ast, *value, aliases, true, hints)
            }
            Expr::Closure { .. } => !self.expr_mentions_any(ast, expr_id, aliases),
            Expr::Derive { base, body, .. } => {
                !self.expr_mentions_any(ast, *base, aliases)
                    && self.expr_stays_local(ast, *body, aliases, true, hints)
            }
            Expr::Array(items) | Expr::Tuple(items) => items
                .iter()
                .all(|&it| self.expr_stays_local(ast, it, aliases, true, hints)),
            Expr::ArrayComp { source, body, .. } => {
                let src_ok = self
                    .expr_alias_def(ast, *source)
                    .is_some_and(|d| aliases.contains(&d))
                    || self.expr_stays_local(ast, *source, aliases, true, hints);
                src_ok && self.expr_stays_local(ast, *body, aliases, true, hints)
            }
            Expr::Record { fields, spread, .. } => {
                fields.iter().all(|f| {
                    f.explicit_value().map_or_else(
                        || {
                            self.hir
                                .resolve(f.name.span)
                                .and_then(Resolution::definition)
                                .is_none_or(|d| !aliases.contains(&d))
                        },
                        |v| self.expr_stays_local(ast, v, aliases, true, hints),
                    )
                }) && spread.is_none_or(|s| self.expr_stays_local(ast, s, aliases, true, hints))
            }
            Expr::Wrap { args, .. } | Expr::TailJump { args, .. } => args
                .iter()
                .all(|a| self.expr_stays_local(ast, a.value, aliases, true, hints)),
            Expr::RecurJump { args } => args
                .iter()
                .all(|a| self.expr_stays_local(ast, a.value, aliases, true, hints)),
            Expr::Range { start, end, .. } => {
                start.is_none_or(|s| self.expr_stays_local(ast, s, aliases, true, hints))
                    && end.is_none_or(|e| self.expr_stays_local(ast, e, aliases, true, hints))
            }
            Expr::Member { base, .. } => self.expr_stays_local(ast, *base, aliases, true, hints),
            Expr::Interpolated(parts) => parts.iter().all(|p| match p {
                lang_syntax::syntax::StringPart::Text(_) => true,
                lang_syntax::syntax::StringPart::Interpolation(e) => {
                    self.expr_stays_local(ast, *e, aliases, true, hints)
                }
            }),
            Expr::Literal(_)
            | Expr::Unit
            | Expr::Quote(_)
            | Expr::Meta(_)
            | Expr::Accessor(_)
            | Expr::Macro(_)
            | Expr::Hole => true,
            Expr::Map(entries) => entries.iter().all(|&(k, v)| {
                self.expr_stays_local(ast, k, aliases, true, hints)
                    && self.expr_stays_local(ast, v, aliases, true, hints)
            }),
            Expr::In { .. }
            | Expr::DynamicMember { .. }
            | Expr::MappedRecord { .. }
            | Expr::MappedTuple { .. }
            | Expr::MapComp { .. } => !self.expr_mentions_any(ast, expr_id, aliases),
        }
    }
}
