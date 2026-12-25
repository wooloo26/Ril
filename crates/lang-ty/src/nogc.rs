//! Shared static classification for true stack-allocated fixed-size scalar arrays
//! (`Instruction::StackArrayInit`) and immediate non-GC scalar types, used identically by
//! `lang-access` and `lang-mir`.

use std::collections::{BTreeMap, HashMap, HashSet};

use lang_hir::{DefinitionId, Intrinsic, Resolution};
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{
    Ast, Condition, ConditionItem, Expr, ExprId, GuardArm, Mode, Pattern, StmtId, StmtKind,
};

use crate::{
    AdtKind, BoundExpr, StateClause, Ty, TypeRefinement, TypedProgram, Value, ValueUnionMember,
};

const fn fits_machine_int64(lo: i128, hi: i128) -> bool {
    lo <= hi
        && ((lo >= 0 && hi <= u64::MAX as i128)
            || (lo >= i64::MIN as i128 && hi <= i64::MAX as i128))
}

/// Maximum compile-time element count eligible for stack-slot array allocation (`[N]T`).
pub const MAX_STACK_ARRAY_LEN: usize = 8192;

/// Non-escaping, fixed-length compile-time scalar arrays eligible for pure stack-slot allocation
/// (`Instruction::StackArrayInit` — zero GC, zero `malloc`, zero `free`).
#[derive(Clone, Debug, Default)]
pub struct StackArrays {
    /// Maps each qualifying `Expr::Array` / `Expr::ArrayComp` span to its compile-time element count.
    pub init_len: HashMap<Span, usize>,
}

impl TypedProgram {
    /// Returns `true` iff `ty` is represented inline as a single immediate 64-bit word
    /// (or unboxed `f64` inside `GcFloatArray`) with zero child heap allocations.
    pub fn is_immediate_nogc_scalar(&self, ty: &Ty) -> bool {
        let mut active = Vec::new();
        self.is_immediate_nogc_scalar_inner(ty, &mut active)
    }

    fn int_refinements_fit_machine_int(refs: &[TypeRefinement]) -> bool {
        let mut lo = i128::MIN;
        let mut hi = i128::MAX;
        let mut bounded = false;
        for r in refs {
            match r {
                TypeRefinement::IntRange {
                    lo: rlo,
                    hi: rhi,
                    inclusive,
                } => {
                    if let Some(BoundExpr::Const(v)) = rlo {
                        lo = lo.max(*v);
                        bounded = true;
                    }
                    if let Some(BoundExpr::Const(v)) = rhi {
                        let bound = if *inclusive { *v } else { v.saturating_sub(1) };
                        hi = hi.min(bound);
                        bounded = true;
                    }
                }
                TypeRefinement::ValueUnion(members) => {
                    let mut u_lo = i128::MAX;
                    let mut u_hi = i128::MIN;
                    let mut all_int = !members.is_empty();
                    for m in members {
                        match m {
                            ValueUnionMember::Literal(Value::Int(n))
                                if let Some(v) = num_traits::ToPrimitive::to_i128(n) =>
                            {
                                u_lo = u_lo.min(v);
                                u_hi = u_hi.max(v);
                            }
                            ValueUnionMember::IntRange {
                                lo: Some(BoundExpr::Const(rl)),
                                hi: Some(BoundExpr::Const(rh)),
                                inclusive,
                            } => {
                                u_lo = u_lo.min(*rl);
                                u_hi = u_hi.max(if *inclusive {
                                    *rh
                                } else {
                                    rh.saturating_sub(1)
                                });
                            }
                            _ => {
                                all_int = false;
                                break;
                            }
                        }
                    }
                    if all_int {
                        lo = lo.max(u_lo);
                        hi = hi.min(u_hi);
                        bounded = true;
                    }
                }
                _ => {}
            }
        }
        bounded && fits_machine_int64(lo, hi)
    }

    fn is_immediate_nogc_scalar_inner(&self, ty: &Ty, active: &mut Vec<DefinitionId>) -> bool {
        match ty {
            Ty::Bool | Ty::Unit | Ty::Never | Ty::F32 | Ty::F64 => true,
            Ty::Literal(Value::Bool(_)) => true,
            Ty::Literal(Value::Int(n)) => {
                num_traits::ToPrimitive::to_i128(n).is_some_and(|v| fits_machine_int64(v, v))
            }
            Ty::Refined(base, refs) => {
                if matches!(base.as_ref(), Ty::Int) {
                    Self::int_refinements_fit_machine_int(refs)
                } else {
                    self.is_immediate_nogc_scalar_inner(base, active)
                }
            }
            Ty::Adt(adt) => {
                if active.contains(&adt.definition) {
                    return false;
                }
                match adt.kind {
                    AdtKind::Nominal => {
                        if self.hir.unit_constructor(adt.definition)
                            || self.hir.is_sys_buffer(adt.definition)
                            || self.hir.is_sys_region_token(adt.definition)
                            || self.hir.is_ffi_owned_handle(adt.definition)
                            || self.hir.is_ffi_cfn(adt.definition)
                            || self.hir.is_sys_atomic(adt.definition)
                            || self.hir.is_sync_mutex_lock(adt.definition)
                            || self.hir.is_sync_chan_tx(adt.definition)
                            || self.hir.is_sync_chan_rx(adt.definition)
                            || (self
                                .hir
                                .is_stdlib_file(self.hir.definition(adt.definition).name.span.file)
                                && self.hir.definition(adt.definition).name.value == "Region")
                        {
                            return true;
                        }
                        if adt.is_let {
                            return false;
                        }
                        if let Some(rep) = self.nominal_layout(adt) {
                            active.push(adt.definition);
                            let ok = self.is_immediate_nogc_scalar_inner(&rep, active);
                            active.pop();
                            ok
                        } else {
                            false
                        }
                    }
                    AdtKind::Sum => self.is_pure_tag_sum(adt.definition),
                }
            }
            _ => false,
        }
    }

    /// Computes all fixed-size non-escaping stack-slot scalar arrays across the program
    /// (including embedded stdlib modules such as `std/crypto` and `std/sys`).
    pub fn compute_stack_arrays(&self) -> StackArrays {
        let mut out = StackArrays::default();
        for file in self.hir.files() {
            self.scan_stmts_for_stack_arrays(file.id, &file.ast.items, &mut out);
        }
        out
    }

    fn scan_stmts_for_stack_arrays(&self, file: FileId, stmts: &[StmtId], out: &mut StackArrays) {
        let ast = &self.hir.file(file).ast;
        for (idx, &stmt_id) in stmts.iter().enumerate() {
            let stmt = &ast.stmt(stmt_id).value;
            match &stmt.kind {
                StmtKind::Function(func) => {
                    if let Some(body) = func.body {
                        self.scan_expr_for_stack_arrays(file, body, out);
                    }
                }
                StmtKind::Sub { items, .. } => {
                    self.scan_stmts_for_stack_arrays(file, items, out);
                }
                StmtKind::Binding(binding) => {
                    if let Some(val) = binding.value {
                        self.scan_expr_for_stack_arrays(file, val, out);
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
                            if self.binding_stays_local_in_block(ast, def_id, rest) {
                                out.init_len.insert(ast.expr(val).span, const_len);
                            }
                        }
                    }
                    if let Some(fb) = binding.fallback {
                        self.scan_expr_for_stack_arrays(file, fb, out);
                    }
                }
                StmtKind::Defer(body) | StmtKind::Expr(body) => {
                    self.scan_expr_for_stack_arrays(file, *body, out);
                }
                StmtKind::With(handler) => {
                    self.scan_expr_for_stack_arrays(file, handler.value, out);
                }
                StmtKind::WithExpr { desugared, .. } => {
                    self.scan_expr_for_stack_arrays(file, *desugared, out);
                    break;
                }
                StmtKind::Decl { .. }
                | StmtKind::Type(_)
                | StmtKind::Effect { .. }
                | StmtKind::EffectAlias { .. }
                | StmtKind::ModuleForbids(_)
                | StmtKind::Import(_)
                | StmtKind::Resource(_)
                | StmtKind::Error => {}
            }
        }
    }

    fn scan_expr_for_stack_arrays(&self, file: FileId, expr_id: ExprId, out: &mut StackArrays) {
        let ast = &self.hir.file(file).ast;
        match &ast.expr(expr_id).value {
            Expr::Block { statements, .. } => {
                self.scan_stmts_for_stack_arrays(file, statements, out);
            }
            Expr::With {
                handlers,
                statements,
                ..
            } => {
                for h in handlers {
                    self.scan_expr_for_stack_arrays(file, h.value, out);
                }
                self.scan_stmts_for_stack_arrays(file, statements, out);
            }
            Expr::Closure { body, .. } => {
                self.scan_expr_for_stack_arrays(file, *body, out);
            }
            Expr::Derive { base, body, .. } => {
                self.scan_expr_for_stack_arrays(file, *base, out);
                self.scan_expr_for_stack_arrays(file, *body, out);
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                self.scan_condition_for_stack_arrays(file, condition, out);
                self.scan_expr_for_stack_arrays(file, *yes, out);
                if let Some(n) = no {
                    self.scan_expr_for_stack_arrays(file, *n, out);
                }
            }
            Expr::Match { value, arms, .. } => {
                self.scan_expr_for_stack_arrays(file, *value, out);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.scan_condition_for_stack_arrays(file, g, out);
                    }
                    self.scan_expr_for_stack_arrays(file, arm.body, out);
                }
            }
            Expr::GuardMatch { arms, .. } => {
                for arm in arms {
                    match arm {
                        GuardArm::Wildcard(body) => {
                            self.scan_expr_for_stack_arrays(file, *body, out);
                        }
                        GuardArm::Cond { condition, body } => {
                            self.scan_condition_for_stack_arrays(file, condition, out);
                            self.scan_expr_for_stack_arrays(file, *body, out);
                        }
                    }
                }
            }
            Expr::RecurLoop {
                inits, body, exit, ..
            } => {
                for init in inits {
                    self.scan_expr_for_stack_arrays(file, init.value, out);
                }
                self.scan_expr_for_stack_arrays(file, *body, out);
                if let Some(e) = exit {
                    self.scan_expr_for_stack_arrays(file, *e, out);
                }
            }
            Expr::RecurIn { source, body, .. } => {
                self.scan_expr_for_stack_arrays(file, *source, out);
                self.scan_expr_for_stack_arrays(file, *body, out);
            }
            Expr::Call { callee, args } => {
                self.scan_expr_for_stack_arrays(file, *callee, out);
                for a in args {
                    self.scan_expr_for_stack_arrays(file, a.value, out);
                }
            }
            Expr::Pipeline { value, target, .. } => {
                self.scan_expr_for_stack_arrays(file, *value, out);
                self.scan_expr_for_stack_arrays(file, *target, out);
            }
            Expr::Binary { left, right, .. } => {
                self.scan_expr_for_stack_arrays(file, *left, out);
                self.scan_expr_for_stack_arrays(file, *right, out);
            }
            Expr::Unary { value, .. }
            | Expr::Cast { value, .. }
            | Expr::Raw { base: value, .. } => {
                self.scan_expr_for_stack_arrays(file, *value, out);
            }
            Expr::Transfer { value: Some(v), .. } => {
                self.scan_expr_for_stack_arrays(file, *v, out);
            }
            Expr::Array(items) | Expr::Tuple(items) => {
                for &it in items {
                    self.scan_expr_for_stack_arrays(file, it, out);
                }
            }
            Expr::ArrayComp { source, body, .. } => {
                self.scan_expr_for_stack_arrays(file, *source, out);
                self.scan_expr_for_stack_arrays(file, *body, out);
            }
            Expr::Record { fields, spread, .. } => {
                for f in fields {
                    if let Some(v) = f.value {
                        self.scan_expr_for_stack_arrays(file, v, out);
                    }
                }
                if let Some(s) = spread {
                    self.scan_expr_for_stack_arrays(file, *s, out);
                }
            }
            Expr::Index { base, index, .. } => {
                self.scan_expr_for_stack_arrays(file, *base, out);
                self.scan_expr_for_stack_arrays(file, *index, out);
            }
            Expr::Wrap { args, .. } => {
                for a in args {
                    self.scan_expr_for_stack_arrays(file, a.value, out);
                }
            }
            Expr::RecurJump { args } => {
                for a in args {
                    self.scan_expr_for_stack_arrays(file, a.value, out);
                }
            }
            _ => {}
        }
    }

    fn scan_condition_for_stack_arrays(
        &self,
        file: FileId,
        condition: &Condition,
        out: &mut StackArrays,
    ) {
        for item in &condition.items {
            match item {
                ConditionItem::Expr(e) | ConditionItem::Let { value: e, .. } => {
                    self.scan_expr_for_stack_arrays(file, *e, out);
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

    fn binding_stays_local_in_block(&self, ast: &Ast, root: DefinitionId, rest: &[StmtId]) -> bool {
        let mut aliases = HashSet::new();
        aliases.insert(root);
        self.stmts_stay_local(ast, rest, &mut aliases, true)
    }

    fn stmts_stay_local(
        &self,
        ast: &Ast,
        stmts: &[StmtId],
        aliases: &mut HashSet<DefinitionId>,
        tail_escapes: bool,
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
                        } else if !self.expr_stays_local(ast, val, aliases, true) {
                            return false;
                        }
                    }
                    if let Some(fb) = binding.fallback
                        && !self.expr_stays_local(ast, fb, aliases, false)
                    {
                        return false;
                    }
                }
                StmtKind::Expr(expr) => {
                    let escapes = is_last && tail_escapes;
                    if !self.expr_stays_local(ast, *expr, aliases, escapes) {
                        return false;
                    }
                }
                StmtKind::Defer(body) => {
                    if !self.expr_stays_local(ast, *body, aliases, false) {
                        return false;
                    }
                }
                StmtKind::With(handler) => {
                    if !self.expr_stays_local(ast, handler.value, aliases, true) {
                        return false;
                    }
                }
                StmtKind::WithExpr { desugared, .. } => {
                    if !self.expr_stays_local(ast, *desugared, aliases, tail_escapes) {
                        return false;
                    }
                    break;
                }
                StmtKind::Function(_)
                | StmtKind::Sub { .. }
                | StmtKind::Decl { .. }
                | StmtKind::Type(_)
                | StmtKind::Effect { .. }
                | StmtKind::EffectAlias { .. }
                | StmtKind::ModuleForbids(_)
                | StmtKind::Import(_)
                | StmtKind::Resource(_)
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
        if ast.is_synthetic(expr_id) {
            return match &ast.expr(expr_id).value {
                Expr::Closure { body, .. } => self.expr_mentions_any(ast, *body, aliases),
                Expr::Block {
                    statements,
                    helpers,
                } => statements.iter().chain(helpers).any(|&s| {
                    self.hir
                        .references_within(ast.stmt(s).span)
                        .any(|(_, def_id)| aliases.contains(&def_id))
                }),
                _ => false,
            };
        }
        let span = ast.expr(expr_id).span;
        self.hir
            .references_within(span)
            .any(|(_, def_id)| aliases.contains(&def_id))
    }

    fn call_arg_safe_for_stack_array(
        &self,
        ast: &Ast,
        callee_expr: ExprId,
        arg_mode: Mode,
        arg_expr: ExprId,
        aliases: &HashSet<DefinitionId>,
    ) -> bool {
        if arg_mode == Mode::Shared {
            return !self.expr_mentions_any(ast, arg_expr, aliases);
        }
        let (is_ref_or_mut, inner) = match &ast.expr(arg_expr).value {
            Expr::Unary { op, value } if matches!(op.value.as_str(), "ref" | "mut") => {
                (true, *value)
            }
            Expr::Unary { op, value } if op.value == "^mut" => {
                return !self.expr_mentions_any(ast, *value, aliases);
            }
            _ => (matches!(arg_mode, Mode::Ref | Mode::Mut), arg_expr),
        };
        let Some(src_def) = self.expr_alias_def(ast, inner) else {
            return self.expr_stays_local(ast, arg_expr, aliases, true);
        };
        if !aliases.contains(&src_def) {
            return true;
        }
        let callee_node = ast.expr(callee_expr);
        if let Expr::Path(path) = &callee_node.value
            && let Some(def_id) = self.hir.resolve(path.span).and_then(Resolution::definition)
            && let Some(intr) = self.hir.intrinsic(def_id)
        {
            // Fixed-size stack arrays support non-resizing intrinsics only (no `Array::push`/`pop`).
            return matches!(
                intr,
                Intrinsic::Len
                    | Intrinsic::ArraySwap
                    | Intrinsic::ArrayReverse
                    | Intrinsic::ArraySort
                    | Intrinsic::ArrayWithSplitMut
                    | Intrinsic::SysArenaFixed
                    | Intrinsic::SysWriteBuf
                    | Intrinsic::SysReadBuf
            );
        }
        let callee_sig = match self.types.get(&callee_node.span) {
            Some(Ty::Callable(sig)) => Some(sig.as_ref()),
            _ => {
                if let Expr::Path(path) = &callee_node.value
                    && let Some(def_id) =
                        self.hir.resolve(path.span).and_then(Resolution::definition)
                {
                    self.callables.get(&def_id).map(AsRef::as_ref)
                } else {
                    None
                }
            }
        };
        let Some(sig) = callee_sig else {
            return false;
        };
        let retains_or_returns = sig.state.iter().any(|s| {
            matches!(
                s,
                StateClause::Capture | StateClause::Return(_) | StateClause::Share
            )
        });
        if retains_or_returns {
            return false;
        }
        if is_ref_or_mut {
            return sig.result_mode != Mode::Ref && sig.result_mode != Mode::Shared;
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
    ) -> bool {
        let node = ast.expr(expr_id);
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
                        && self.expr_stays_local(ast, *index, aliases, true);
                }
                let base_ok = if let Some(d) = self.expr_alias_def(ast, *base)
                    && aliases.contains(&d)
                {
                    true
                } else {
                    self.expr_stays_local(ast, *base, aliases, true)
                };
                base_ok && self.expr_stays_local(ast, *index, aliases, true)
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
                            || self.expr_stays_local(ast, *base, aliases, true);
                        b_ok && self.expr_stays_local(ast, *index, aliases, true)
                    }
                    _ => self.expr_stays_local(ast, *left, aliases, true),
                };
                left_ok && self.expr_stays_local(ast, *right, aliases, true)
            }
            Expr::Binary { left, right, .. } => {
                self.expr_stays_local(ast, *left, aliases, true)
                    && self.expr_stays_local(ast, *right, aliases, true)
            }
            Expr::Call { callee, args } => {
                if !self.expr_stays_local(ast, *callee, aliases, true) {
                    return false;
                }
                for arg in args {
                    if !self
                        .call_arg_safe_for_stack_array(ast, *callee, arg.mode, arg.value, aliases)
                    {
                        return false;
                    }
                }
                true
            }
            Expr::Pipeline { value, target, .. } => match &ast.expr(*target).value {
                Expr::Call { callee, args } => {
                    if !self.expr_stays_local(ast, *callee, aliases, true) {
                        return false;
                    }
                    if !self.call_arg_safe_for_stack_array(
                        ast,
                        *callee,
                        Mode::Plain,
                        *value,
                        aliases,
                    ) {
                        return false;
                    }
                    for arg in args {
                        if !self.call_arg_safe_for_stack_array(
                            ast, *callee, arg.mode, arg.value, aliases,
                        ) {
                            return false;
                        }
                    }
                    true
                }
                _ => self.call_arg_safe_for_stack_array(ast, *target, Mode::Plain, *value, aliases),
            },
            Expr::Block { statements, .. } => {
                let mut inner_aliases = aliases.clone();
                self.stmts_stay_local(ast, statements, &mut inner_aliases, value_escapes)
            }
            Expr::With {
                handlers,
                statements,
                ..
            } => {
                for h in handlers {
                    if !self.expr_stays_local(ast, h.value, aliases, true) {
                        return false;
                    }
                }
                let mut inner_aliases = aliases.clone();
                self.stmts_stay_local(ast, statements, &mut inner_aliases, value_escapes)
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                for item in &condition.items {
                    let e = match item {
                        ConditionItem::Expr(e) | ConditionItem::Let { value: e, .. } => *e,
                    };
                    if !self.expr_stays_local(ast, e, aliases, true) {
                        return false;
                    }
                }
                self.expr_stays_local(ast, *yes, aliases, value_escapes)
                    && no.is_none_or(|n| self.expr_stays_local(ast, n, aliases, value_escapes))
            }
            Expr::Match { value, arms, .. } => {
                if !self.expr_stays_local(ast, *value, aliases, true) {
                    return false;
                }
                arms.iter().all(|arm| {
                    arm.guard.as_ref().is_none_or(|cond| {
                        cond.items.iter().all(|item| {
                            let e = match item {
                                ConditionItem::Expr(e) | ConditionItem::Let { value: e, .. } => *e,
                            };
                            self.expr_stays_local(ast, e, aliases, true)
                        })
                    }) && self.expr_stays_local(ast, arm.body, aliases, value_escapes)
                })
            }
            Expr::GuardMatch { arms, .. } => arms.iter().all(|arm| match arm {
                GuardArm::Wildcard(body) => {
                    self.expr_stays_local(ast, *body, aliases, value_escapes)
                }
                GuardArm::Cond { condition, body } => {
                    condition.items.iter().all(|item| {
                        let e = match item {
                            ConditionItem::Expr(e) | ConditionItem::Let { value: e, .. } => *e,
                        };
                        self.expr_stays_local(ast, e, aliases, true)
                    }) && self.expr_stays_local(ast, *body, aliases, value_escapes)
                }
            }),
            Expr::RecurLoop {
                inits, body, exit, ..
            } => {
                inits
                    .iter()
                    .all(|init| self.expr_stays_local(ast, init.value, aliases, true))
                    && self.expr_stays_local(ast, *body, aliases, value_escapes)
                    && exit.is_none_or(|e| self.expr_stays_local(ast, e, aliases, value_escapes))
            }
            Expr::RecurIn { source, body, .. } => {
                let src_ok = self
                    .expr_alias_def(ast, *source)
                    .is_some_and(|d| aliases.contains(&d))
                    || self.expr_stays_local(ast, *source, aliases, true);
                src_ok && self.expr_stays_local(ast, *body, aliases, false)
            }
            Expr::Transfer { value, .. } => {
                value.is_none_or(|v| self.expr_stays_local(ast, v, aliases, true))
            }
            Expr::Unary { value, .. }
            | Expr::Cast { value, .. }
            | Expr::Raw { base: value, .. } => self.expr_stays_local(ast, *value, aliases, true),
            Expr::Closure { .. } => !self.expr_mentions_any(ast, expr_id, aliases),
            Expr::Derive { base, body, .. } => {
                !self.expr_mentions_any(ast, *base, aliases)
                    && self.expr_stays_local(ast, *body, aliases, true)
            }
            Expr::Array(items) | Expr::Tuple(items) => items
                .iter()
                .all(|&it| self.expr_stays_local(ast, it, aliases, true)),
            Expr::ArrayComp { source, body, .. } => {
                let src_ok = self
                    .expr_alias_def(ast, *source)
                    .is_some_and(|d| aliases.contains(&d))
                    || self.expr_stays_local(ast, *source, aliases, true);
                src_ok && self.expr_stays_local(ast, *body, aliases, true)
            }
            Expr::Record { fields, spread, .. } => {
                fields.iter().all(|f| {
                    f.value.map_or_else(
                        || {
                            self.hir
                                .resolve(f.name.span)
                                .and_then(Resolution::definition)
                                .is_none_or(|d| !aliases.contains(&d))
                        },
                        |v| self.expr_stays_local(ast, v, aliases, true),
                    )
                }) && spread.is_none_or(|s| self.expr_stays_local(ast, s, aliases, true))
            }
            Expr::Wrap { args, .. } => args
                .iter()
                .all(|a| self.expr_stays_local(ast, a.value, aliases, true)),
            Expr::RecurJump { args } => args
                .iter()
                .all(|a| self.expr_stays_local(ast, a.value, aliases, true)),
            Expr::Range { start, end, .. } => {
                start.is_none_or(|s| self.expr_stays_local(ast, s, aliases, true))
                    && end.is_none_or(|e| self.expr_stays_local(ast, e, aliases, true))
            }
            Expr::Member { base, .. } => self.expr_stays_local(ast, *base, aliases, true),
            Expr::Interpolated(parts) => parts.iter().all(|p| match p {
                lang_syntax::syntax::StringPart::Text(_) => true,
                lang_syntax::syntax::StringPart::Interpolation(e) => {
                    self.expr_stays_local(ast, *e, aliases, true)
                }
            }),
            Expr::Literal(_)
            | Expr::Unit
            | Expr::Quote(_)
            | Expr::Meta(_)
            | Expr::MetaBlock { .. }
            | Expr::Accessor(_)
            | Expr::Hole => true,
            Expr::Map(entries) => entries.iter().all(|&(k, v)| {
                self.expr_stays_local(ast, k, aliases, true)
                    && self.expr_stays_local(ast, v, aliases, true)
            }),
            Expr::In { .. }
            | Expr::DynamicMember { .. }
            | Expr::MappedRecord { .. }
            | Expr::MappedTuple { .. }
            | Expr::MapComp { .. } => !self.expr_mentions_any(ast, expr_id, aliases),
        }
    }
}
