mod builtins;
mod calls;
mod closures;
mod control;
mod effects;
mod equality;
mod expr;
mod ffi_schema;
mod loops;
mod ops;
mod parallel;
mod pattern;
mod slice;
mod work;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use lang_abi::ops::AbiTy;
use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::{
    diag::Diagnostic,
    span::{FileId, Span},
};
use lang_ty::{
    self as ty, Ty, TypedProgram, Value,
    tir::{
        TirAssignOp, TirBinaryOp, TirCondItem, TirConst, TirExpr, TirExprId, TirFn, TirGuardArm,
        TirHandler, TirInSource, TirMatchArm, TirMember, TirNavStep, TirPat, TirPatId, TirProgram,
        TirRecordField, TirRecurArg, TirRecurInit, TirResourceKind, TirStmt, TirStmtId,
        TirStringPart, TirUnaryOp,
    },
};

use self::work::build_test_dispatch;
use super::{
    Block, BlockId, DraftOp, FloatBinOp, FloatCmpOp, FloatUnaryOp, Function, FunctionId,
    Instruction, IntBinOp, IntLowering, IntUnaryOp, ManagedInt, MirTy, Program, Register,
    RuntimeOp, SourceLocEntry, Target, Terminator,
};

type Result<T> = std::result::Result<T, Diagnostic>;
type Locals = BTreeMap<DefinitionId, Register>;

enum NativeBody<'a> {
    ParFork(parallel::Fork),
    Expression(TirExprId),
    ParCall(TirExprId),
    ParStored,
    Statements(Vec<TirStmtId>),
    CtlArmAdapter {
        op_arity: usize,
        abort_k_first: bool,
        omit_k: bool,
    },
    Accessor(&'a [(bool, lang_ty::tir::TirAccessorStep)]),
    Constructor(&'a str, usize),
    TagConstructor(String, usize),
    Primitive(RuntimeOp, usize),
    FloatIntrinsic(lang_hir::Intrinsic, bool, usize),
    EffectOp(DefinitionId, String, usize),
}

pub(super) fn lower_with_no(
    typed: &TypedProgram,
    no: lang_source::target::NoProfile,
    lowering_plan: Option<&lang_ty::LoweringPlan>,
) -> Result<Program> {
    let file = typed.hir.entry;
    let entry = typed
        .hir
        .definitions()
        .find(|(_, def)| {
            def.name.value == "main"
                && def.name.span.file == file
                && def.kind == DefinitionKind::Function
        })
        .map(|(id, _)| id)
        .ok_or_else(|| Diagnostic::unsupported("native lowering requires an executable entry"))?;
    let mut lowering = Lowering::new(typed, no, lowering_plan);
    let entry_strict_flat = lowering.fn_is_nogc(entry, AllocMode::Gc);
    let entry_mode = if entry_strict_flat {
        AllocMode::Stack
    } else {
        AllocMode::Gc
    };
    let entry = lowering.queue(Work::Named {
        id: entry,
        types: BTreeMap::new(),
        captures: Vec::new(),
        statics: BTreeMap::new(),
        alloc_mode: entry_mode,
        for_addr_taken: false,
        caller_strict_flat: entry_strict_flat,
    });
    for (&def_id, symbol) in &typed.interrupt_fns {
        let fn_id = lowering.queue(Work::Named {
            id: def_id,
            types: BTreeMap::new(),
            captures: Vec::new(),
            statics: BTreeMap::new(),
            alloc_mode: AllocMode::Stack,
            for_addr_taken: false,
            caller_strict_flat: true,
        });
        lowering.interrupts.push(crate::InterruptFn {
            symbol: symbol.clone(),
            function: fn_id,
        });
    }
    let mut functions = Vec::new();
    while let Some(work) = lowering.queued.get(functions.len()).cloned() {
        let chain = lowering
            .work_mono_chains
            .get(functions.len())
            .cloned()
            .unwrap_or_default();
        functions.push(lowering.function(work, chain)?);
    }
    Ok(Program {
        target: lowering.target,
        no,
        target_triple: typed.hir.target_triple.clone(),
        entry,
        functions,
        source_locs: lowering.source_locs,
        rodata: lowering.rodata,
        statics: lowering.statics,
        interrupts: lowering.interrupts,
        tag_names: lowering.tag_names,
        record_shapes: lowering.record_shapes,
        foreign_fns: lowering.foreign_fns,
        exports: lowering.exports,
    })
}

/// Lowers a library package (no `fn main`) by queuing all root `pub fn` items as exports.
pub(super) fn lower_library_with_no(
    typed: &TypedProgram,
    no: lang_source::target::NoProfile,
    lowering_plan: Option<&lang_ty::LoweringPlan>,
) -> Result<Program> {
    let mut lowering = Lowering::new(typed, no, lowering_plan);
    let mut pub_defs: Vec<DefinitionId> = typed
        .hir
        .definitions()
        .filter_map(|(id, def)| {
            if def.kind == DefinitionKind::Function
                && def.visibility == lang_syntax::syntax::Visibility::Public
                && !typed.hir.is_stdlib_file(def.name.span.file)
                && !typed.hir.is_decl_fn(id)
                && !typed.interrupt_fns.contains_key(&id)
                && def.name.span.file != FileId::BUILTIN
                && typed.hir.operation_effect(id).is_none()
            {
                let is_generic = def.stmt.is_some_and(|s| {
                    matches!(
                        &typed.hir.file(def.name.span.file).ast.stmt(s).value.kind,
                        lang_syntax::syntax::StmtKind::Function(f) if !f.generics.is_empty() || f.is_meta || f.is_with
                    )
                });
                (!is_generic).then_some(id)
            } else {
                None
            }
        })
        .collect();
    pub_defs.sort();
    for def_id in pub_defs {
        let export_strict_flat = lowering.fn_is_nogc(def_id, AllocMode::Gc);
        let export_alloc = if export_strict_flat {
            AllocMode::Stack
        } else {
            AllocMode::Gc
        };
        let fn_id = lowering.queue(Work::Named {
            id: def_id,
            types: BTreeMap::new(),
            captures: Vec::new(),
            statics: BTreeMap::new(),
            alloc_mode: export_alloc,
            for_addr_taken: false,
            caller_strict_flat: export_strict_flat,
        });
        if let Some(exp) = lowering.build_exported_fn(def_id, fn_id) {
            lowering.exports.push(exp);
        }
    }
    for (&def_id, symbol) in &typed.interrupt_fns {
        let fn_id = lowering.queue(Work::Named {
            id: def_id,
            types: BTreeMap::new(),
            captures: Vec::new(),
            statics: BTreeMap::new(),
            alloc_mode: AllocMode::Stack,
            for_addr_taken: false,
            caller_strict_flat: true,
        });
        lowering.interrupts.push(crate::InterruptFn {
            symbol: symbol.clone(),
            function: fn_id,
        });
    }
    let mut functions = Vec::new();
    while let Some(work) = lowering.queued.get(functions.len()).cloned() {
        let chain = lowering
            .work_mono_chains
            .get(functions.len())
            .cloned()
            .unwrap_or_default();
        functions.push(lowering.function(work, chain)?);
    }
    let entry = FunctionId(0);
    Ok(Program {
        target: lowering.target,
        no,
        target_triple: typed.hir.target_triple.clone(),
        entry,
        functions,
        source_locs: lowering.source_locs,
        rodata: lowering.rodata,
        statics: lowering.statics,
        interrupts: lowering.interrupts,
        tag_names: lowering.tag_names,
        record_shapes: lowering.record_shapes,
        foreign_fns: lowering.foreign_fns,
        exports: lowering.exports,
    })
}

pub(super) fn lower_tests_with_no(
    typed: &TypedProgram,
    tests: &[DefinitionId],
    target: lang_source::target::CompileTarget,
    no: lang_source::target::NoProfile,
    lowering_plan: Option<&lang_ty::LoweringPlan>,
) -> Result<super::LoweredTestSuite> {
    let mut lowering = Lowering::new(typed, no, lowering_plan);
    lowering.target = target;
    let is_nogc = no.is_nogc() || target == lang_source::target::CompileTarget::C;
    let mut test_fns = Vec::with_capacity(tests.len());
    for &def_id in tests {
        // Each test has its own declared memory contract, even when
        // the shared test dispatcher is managed.
        let strict = is_nogc || lowering.fn_is_nogc(def_id, AllocMode::Gc);
        let fn_id = lowering.queue(Work::Named {
            id: def_id,
            types: BTreeMap::new(),
            captures: Vec::new(),
            statics: BTreeMap::new(),
            alloc_mode: if strict {
                AllocMode::Stack
            } else {
                AllocMode::Gc
            },
            for_addr_taken: !strict,
            caller_strict_flat: strict,
        });
        test_fns.push(fn_id);
    }
    let mut functions = Vec::new();
    while let Some(work) = lowering.queued.get(functions.len()).cloned() {
        let chain = lowering
            .work_mono_chains
            .get(functions.len())
            .cloned()
            .unwrap_or_default();
        functions.push(lowering.function(work, chain)?);
    }
    let entry = FunctionId(functions.len());
    functions.push(build_test_dispatch(&test_fns, is_nogc));
    Ok(super::LoweredTestSuite {
        program: Program {
            target: lowering.target,
            no,
            target_triple: typed.hir.target_triple.clone(),
            entry,
            functions,
            source_locs: lowering.source_locs,
            rodata: lowering.rodata,
            statics: lowering.statics,
            interrupts: lowering.interrupts,
            tag_names: lowering.tag_names,
            record_shapes: lowering.record_shapes,
            foreign_fns: lowering.foreign_fns,
            exports: lowering.exports,
        },
        test_fns,
    })
}

struct Lowering<'a> {
    typed: &'a TypedProgram,
    tir: &'a TirProgram,
    target: lang_source::target::CompileTarget,
    no: lang_source::target::NoProfile,
    #[allow(dead_code, reason = "consumed by per-function memory policy lowering")]
    lowering_plan: Option<&'a lang_ty::LoweringPlan>,
    stack_arrays: std::borrow::Cow<'a, lang_ty::StackArrays>,
    queued: Vec<Work>,
    work_mono_chains: Vec<Vec<DefinitionId>>,
    named_index: HashMap<DefinitionId, Vec<FunctionId>>,
    ctor_index: HashMap<(DefinitionId, usize), FunctionId>,
    tag_ctor_index: HashMap<(String, usize), FunctionId>,
    prim_index: HashMap<DefinitionId, FunctionId>,
    float_intr_index: HashMap<(DefinitionId, bool), FunctionId>,
    effect_op_index: HashMap<(DefinitionId, String), FunctionId>,
    closure_index: HashMap<TirExprId, Vec<FunctionId>>,
    fork_index: HashMap<parallel::Fork, FunctionId>,
    defer_index: HashMap<TirExprId, Vec<FunctionId>>,
    stmt_thunk_index: HashMap<Span, Vec<FunctionId>>,
    tail_scc_index: HashMap<DefinitionId, Vec<FunctionId>>,
    adapter_index: HashMap<(usize, bool, bool), FunctionId>,
    used_symbols: HashSet<String>,
    source_locs: Vec<SourceLocEntry>,
    rodata: Vec<crate::ConstBlob>,
    rodata_index: HashMap<[u8; 32], usize>,
    statics: Vec<crate::StaticSlot>,
    static_index: HashMap<DefinitionId, usize>,
    interrupts: Vec<crate::InterruptFn>,
    tag_names: Vec<String>,
    tag_index: HashMap<String, u32>,
    record_shapes: Vec<Vec<(String, bool)>>,
    record_shape_index: HashMap<Vec<(String, bool)>, u32>,
    effect_ops: HashMap<String, u64>,
    foreign_fns: Vec<crate::ForeignFn>,
    foreign_index: HashMap<DefinitionId, crate::ForeignFnId>,
    exports: Vec<crate::ExportedFn>,
}

impl<'a> Lowering<'a> {
    fn new(
        typed: &'a TypedProgram,
        no: lang_source::target::NoProfile,
        lowering_plan: Option<&'a lang_ty::LoweringPlan>,
    ) -> Self {
        let tir = typed.tir();
        let reserved_tags: Vec<String> = ["None", "Some", "Ok", "Err", "Set"]
            .into_iter()
            .map(str::to_owned)
            .collect();
        let tag_index: HashMap<String, u32> = reserved_tags
            .iter()
            .enumerate()
            .map(|(i, s)| (s.clone(), i as u32))
            .collect();
        let stack_arrays = match lowering_plan {
            Some(plan) => std::borrow::Cow::Borrowed(&plan.stack_arrays),
            None => std::borrow::Cow::Owned(typed.compute_stack_arrays()),
        };
        Self {
            typed,
            tir,
            target: typed.hir.target,
            no,
            lowering_plan,
            stack_arrays,
            queued: Vec::new(),
            work_mono_chains: Vec::new(),
            named_index: HashMap::new(),
            ctor_index: HashMap::new(),
            tag_ctor_index: HashMap::new(),
            prim_index: HashMap::new(),
            float_intr_index: HashMap::new(),
            effect_op_index: HashMap::new(),
            closure_index: HashMap::new(),
            fork_index: HashMap::new(),
            defer_index: HashMap::new(),
            stmt_thunk_index: HashMap::new(),
            tail_scc_index: HashMap::new(),
            adapter_index: HashMap::new(),
            used_symbols: HashSet::new(),
            source_locs: Vec::new(),
            rodata: Vec::new(),
            rodata_index: HashMap::new(),
            statics: Vec::new(),
            static_index: HashMap::new(),
            interrupts: Vec::new(),
            tag_names: reserved_tags,
            tag_index,
            record_shapes: Vec::new(),
            record_shape_index: HashMap::new(),
            effect_ops: HashMap::new(),
            foreign_fns: Vec::new(),
            foreign_index: HashMap::new(),
            exports: Vec::new(),
        }
    }

    pub(super) fn is_boxed(&self, id: DefinitionId) -> bool {
        self.tir.boxed_vars.contains(&id)
    }

    pub(super) fn is_top_level(&self, id: DefinitionId) -> bool {
        self.tir.function(id).is_some_and(|f| f.is_top_level)
    }

    pub(super) fn supports_stack_flat(&self) -> bool {
        !self.target.is_js() && !self.target.is_py()
    }

    pub(super) fn fn_is_nogc(&self, id: DefinitionId, caller_alloc: AllocMode) -> bool {
        self.supports_stack_flat()
            && (self.no.is_nogc()
                || self.target.is_c()
                || caller_alloc == AllocMode::Stack
                || self.typed.callables.get(&id).is_some_and(|c| {
                    c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Gc)
                }))
    }

    pub(super) fn fn_is_inferred_unmanaged(&self, id: DefinitionId) -> bool {
        self.supports_stack_flat()
            && self
                .lowering_plan
                .is_some_and(|plan| plan.inferred_unmanaged_fns.contains(&id))
    }

    pub(super) fn specialize_tail_types(
        &self,
        cur_types: &BTreeMap<DefinitionId, Ty>,
        tid: DefinitionId,
        jump_span: Span,
    ) -> BTreeMap<DefinitionId, Ty> {
        let mut next = if self.is_top_level(tid) {
            BTreeMap::new()
        } else {
            cur_types.clone()
        };
        if let Some(arguments) = self.typed.type_arguments.get(&jump_span) {
            next.extend(arguments.iter().map(|(&param, ty)| {
                (
                    param,
                    self.typed
                        .specialize_ty(ty, &BTreeMap::new(), cur_types)
                        .erase_non_layout_refinements(),
                )
            }));
        }
        next
    }

    pub(super) fn tail_node_sort_key(
        &self,
        node: &TailNode,
    ) -> (DefinitionId, Vec<(DefinitionId, String)>) {
        (
            node.0,
            node.1
                .iter()
                .map(|(&k, v)| (k, v.display(&self.typed.hir).to_string()))
                .collect(),
        )
    }

    /// Computes the monomorphic Tarjan SCC containing `(entry, entry_types)` over
    /// `return recur` edges. Returns `(canonical_scc_members, has_self_loop)`.
    pub(super) fn monomorphic_tail_scc(
        &self,
        entry: DefinitionId,
        entry_types: &BTreeMap<DefinitionId, Ty>,
    ) -> (Vec<TailNode>, bool) {
        const MAX_NODES: usize = 256;
        let mut nodes: Vec<TailNode> = vec![(entry, entry_types.clone())];
        let mut adj: Vec<Vec<usize>> = vec![Vec::new()];
        let mut cursor = 0usize;
        while let Some((cur_id, cur_types)) = nodes.get(cursor).cloned() {
            let mut raw = Vec::new();
            if let Some(fun) = self.tir.function(cur_id)
                && let Some(body) = fun.body
            {
                self.collect_tir_tail_jumps(body, &mut raw);
            }
            for (tid, jspan) in raw {
                let next_types = self.specialize_tail_types(&cur_types, tid, jspan);
                let cand = (tid, next_types);
                let target_idx = if let Some(pos) = nodes.iter().position(|n| n == &cand) {
                    pos
                } else if nodes.len() < MAX_NODES {
                    let pos = nodes.len();
                    nodes.push(cand);
                    adj.push(Vec::new());
                    pos
                } else {
                    continue;
                };
                if let Some(edges) = adj.get_mut(cursor)
                    && !edges.contains(&target_idx)
                {
                    edges.push(target_idx);
                }
            }
            cursor += 1;
        }
        let has_self_loop = adj.first().is_some_and(|e| e.contains(&0));
        // Tarjan SCC from root 0.
        struct Tarjan<'a> {
            adj: &'a [Vec<usize>],
            index: usize,
            indices: Vec<Option<usize>>,
            lowlink: Vec<usize>,
            on_stack: Vec<bool>,
            stack: Vec<usize>,
            root_scc: Vec<usize>,
        }
        impl Tarjan<'_> {
            fn strongconnect(&mut self, v: usize) {
                let idx = self.index;
                self.index += 1;
                if let Some(slot) = self.indices.get_mut(v) {
                    *slot = Some(idx);
                }
                if let Some(slot) = self.lowlink.get_mut(v) {
                    *slot = idx;
                }
                self.stack.push(v);
                if let Some(slot) = self.on_stack.get_mut(v) {
                    *slot = true;
                }
                let neighbors = self.adj.get(v).cloned().unwrap_or_default();
                for w in neighbors {
                    if self.indices.get(w).copied().flatten().is_none() {
                        self.strongconnect(w);
                        let wl = self.lowlink.get(w).copied().unwrap_or(usize::MAX);
                        if let Some(vl) = self.lowlink.get_mut(v) {
                            *vl = (*vl).min(wl);
                        }
                    } else if self.on_stack.get(w).copied().unwrap_or(false) {
                        let wi = self.indices.get(w).copied().flatten().unwrap_or(usize::MAX);
                        if let Some(vl) = self.lowlink.get_mut(v) {
                            *vl = (*vl).min(wi);
                        }
                    }
                }
                if self.lowlink.get(v).copied() == self.indices.get(v).copied().flatten() {
                    let mut comp = Vec::new();
                    while let Some(w) = self.stack.pop() {
                        if let Some(slot) = self.on_stack.get_mut(w) {
                            *slot = false;
                        }
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    if comp.contains(&0) {
                        self.root_scc = comp;
                    }
                }
            }
        }
        let n = nodes.len();
        let mut tarjan = Tarjan {
            adj: &adj,
            index: 0,
            indices: vec![None; n],
            lowlink: vec![0; n],
            on_stack: vec![false; n],
            stack: Vec::new(),
            root_scc: Vec::new(),
        };
        tarjan.strongconnect(0);
        let mut scc_members: Vec<TailNode> = tarjan
            .root_scc
            .into_iter()
            .filter_map(|i| nodes.get(i).cloned())
            .collect();
        scc_members.sort_by_key(|m| self.tail_node_sort_key(m));
        (scc_members, has_self_loop)
    }

    fn collect_tir_tail_jumps(&self, expr: TirExprId, out: &mut Vec<(DefinitionId, Span)>) {
        let node = self.tir.expr(expr);
        match &node.kind {
            TirExpr::TailJump { target, args, .. } => {
                if let Some(t) = target {
                    out.push((*t, node.span));
                }
                for a in args {
                    self.collect_tir_tail_jumps(a.value, out);
                }
            }
            TirExpr::Closure { .. } | TirExpr::Accessor(_) | TirExpr::Quote(_) => {}
            TirExpr::Block { stmts, .. } => {
                for &s in stmts {
                    self.collect_tir_stmt_tail_jumps(s, out);
                }
            }
            TirExpr::Derive { base, body, .. } => {
                self.collect_tir_tail_jumps(*base, out);
                self.collect_tir_tail_jumps(*body, out);
            }
            TirExpr::Transparent(v)
            | TirExpr::Unary { value: v, .. }
            | TirExpr::MetaRecur { body: v }
            | TirExpr::MappedRecord { value: v, .. }
            | TirExpr::MappedTuple { value: v } => self.collect_tir_tail_jumps(*v, out),
            TirExpr::Binary { left, right, .. } => {
                self.collect_tir_tail_jumps(*left, out);
                self.collect_tir_tail_jumps(*right, out);
            }
            TirExpr::Assign { target, value, .. } => {
                self.collect_tir_tail_jumps(*target, out);
                self.collect_tir_tail_jumps(*value, out);
            }
            TirExpr::InRange {
                value, start, end, ..
            } => {
                self.collect_tir_tail_jumps(*value, out);
                if let Some(s) = start {
                    self.collect_tir_tail_jumps(*s, out);
                }
                if let Some(e) = end {
                    self.collect_tir_tail_jumps(*e, out);
                }
            }
            TirExpr::InExpr { value, target } => {
                self.collect_tir_tail_jumps(*value, out);
                self.collect_tir_tail_jumps(*target, out);
            }
            TirExpr::Call { callee, args } => {
                self.collect_tir_tail_jumps(*callee, out);
                for a in args {
                    self.collect_tir_tail_jumps(a.value, out);
                }
            }
            TirExpr::Wrap { args } => {
                for &a in args {
                    self.collect_tir_tail_jumps(a, out);
                }
            }
            TirExpr::If { cond, yes, no, .. } => {
                for c in cond {
                    let e = match c {
                        TirCondItem::Expr(e) | TirCondItem::Let { value: e, .. } => *e,
                    };
                    self.collect_tir_tail_jumps(e, out);
                }
                self.collect_tir_tail_jumps(*yes, out);
                if let Some(n) = no {
                    self.collect_tir_tail_jumps(*n, out);
                }
            }
            TirExpr::Per {
                source,
                state,
                body,
                exit,
                ..
            } => {
                match source {
                    lang_ty::tir::TirInSource::Range { start, end, .. } => {
                        self.collect_tir_tail_jumps(*start, out);
                        self.collect_tir_tail_jumps(*end, out);
                    }
                    lang_ty::tir::TirInSource::Array(e)
                    | lang_ty::tir::TirInSource::FloatArray(e)
                    | lang_ty::tir::TirInSource::Bytes(e)
                    | lang_ty::tir::TirInSource::Map(e)
                    | lang_ty::tir::TirInSource::Set(e) => {
                        self.collect_tir_tail_jumps(*e, out);
                    }
                }
                if let Some(st) = state {
                    self.collect_tir_tail_jumps(st.value, out);
                }
                self.collect_tir_tail_jumps(*body, out);
                if let Some(e) = exit {
                    self.collect_tir_tail_jumps(*e, out);
                }
            }
            TirExpr::RecurLoop {
                inits, body, exit, ..
            } => {
                for init in inits {
                    self.collect_tir_tail_jumps(init.value, out);
                }
                self.collect_tir_tail_jumps(*body, out);
                if let Some(e) = exit {
                    self.collect_tir_tail_jumps(*e, out);
                }
            }
            TirExpr::RecurJump { args } => {
                for a in args {
                    self.collect_tir_tail_jumps(a.value, out);
                }
            }
            TirExpr::Match { value, arms, .. } => {
                self.collect_tir_tail_jumps(*value, out);
                self.collect_tir_match_arms_tail_jumps(arms, out);
            }
            TirExpr::GuardMatch { arms, .. } => {
                for arm in arms {
                    match arm {
                        TirGuardArm::Wildcard(b) => self.collect_tir_tail_jumps(*b, out),
                        TirGuardArm::Cond { cond, body, .. } => {
                            for c in cond {
                                let e = match c {
                                    TirCondItem::Expr(e) | TirCondItem::Let { value: e, .. } => *e,
                                };
                                self.collect_tir_tail_jumps(e, out);
                            }
                            self.collect_tir_tail_jumps(*body, out);
                        }
                    }
                }
            }
            TirExpr::Return(v) | TirExpr::Leave(v) | TirExpr::Onward(v) => {
                if let Some(e) = v {
                    self.collect_tir_tail_jumps(*e, out);
                }
            }
            TirExpr::Record { fields, spread, .. } => {
                for f in fields {
                    self.collect_tir_tail_jumps(f.value, out);
                }
                if let Some(s) = spread {
                    self.collect_tir_tail_jumps(*s, out);
                }
            }
            TirExpr::Tuple(items) | TirExpr::Array(items) => {
                for &it in items {
                    self.collect_tir_tail_jumps(it, out);
                }
            }
            TirExpr::ArrayComp { body, .. } => self.collect_tir_tail_jumps(*body, out),
            TirExpr::MapComp { key, value, .. } => {
                self.collect_tir_tail_jumps(*key, out);
                self.collect_tir_tail_jumps(*value, out);
            }
            TirExpr::Map(entries) => {
                for &(k, v) in entries {
                    self.collect_tir_tail_jumps(k, out);
                    self.collect_tir_tail_jumps(v, out);
                }
            }
            TirExpr::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.collect_tir_tail_jumps(*s, out);
                }
                if let Some(e) = end {
                    self.collect_tir_tail_jumps(*e, out);
                }
            }
            TirExpr::Member { base, member } => {
                self.collect_tir_tail_jumps(*base, out);
                if let TirMember::Computed(e) = member {
                    self.collect_tir_tail_jumps(*e, out);
                }
            }
            TirExpr::DynamicMember { args } => {
                for a in args.iter().flatten() {
                    self.collect_tir_tail_jumps(*a, out);
                }
            }
            TirExpr::Index { base, index } => {
                self.collect_tir_tail_jumps(*base, out);
                self.collect_tir_tail_jumps(*index, out);
            }
            TirExpr::Slice {
                base, start, end, ..
            } => {
                self.collect_tir_tail_jumps(*base, out);
                if let Some(s) = start {
                    self.collect_tir_tail_jumps(*s, out);
                }
                if let Some(e) = end {
                    self.collect_tir_tail_jumps(*e, out);
                }
            }
            TirExpr::Navigate { base, steps } => {
                self.collect_tir_tail_jumps(*base, out);
                for st in steps {
                    if let TirNavStep::Index { index, .. } = st {
                        self.collect_tir_tail_jumps(*index, out);
                    } else if let TirNavStep::Member {
                        member: TirMember::Computed(e),
                        ..
                    } = st
                    {
                        self.collect_tir_tail_jumps(*e, out);
                    }
                }
            }
            TirExpr::Interpolated(parts) => {
                for p in parts {
                    if let TirStringPart::Interpolation(e) = p {
                        self.collect_tir_tail_jumps(*e, out);
                    }
                }
            }
            TirExpr::Unit | TirExpr::Lit(_) | TirExpr::Path { .. } | TirExpr::Unsupported => {}
        }
    }

    fn collect_tir_match_arms_tail_jumps(
        &self,
        arms: &[TirMatchArm],
        out: &mut Vec<(DefinitionId, Span)>,
    ) {
        for arm in arms {
            match arm {
                TirMatchArm::Case { guard, body, .. } => {
                    if let Some(g) = guard {
                        for c in g {
                            let e = match c {
                                TirCondItem::Expr(e) | TirCondItem::Let { value: e, .. } => *e,
                            };
                            self.collect_tir_tail_jumps(e, out);
                        }
                    }
                    self.collect_tir_tail_jumps(*body, out);
                }
                TirMatchArm::MetaRecur { arms, .. } => {
                    self.collect_tir_match_arms_tail_jumps(arms, out);
                }
                TirMatchArm::MetaIf { yes, no, .. } => {
                    self.collect_tir_match_arms_tail_jumps(yes, out);
                    self.collect_tir_match_arms_tail_jumps(no, out);
                }
            }
        }
    }

    fn collect_tir_stmt_tail_jumps(&self, stmt: TirStmtId, out: &mut Vec<(DefinitionId, Span)>) {
        match &self.tir.stmt(stmt).kind {
            TirStmt::Binding {
                value, fallback, ..
            } => {
                self.collect_tir_tail_jumps(*value, out);
                if let Some(fb) = fallback {
                    self.collect_tir_tail_jumps(*fb, out);
                }
            }
            TirStmt::Expr(e) => self.collect_tir_tail_jumps(*e, out),
            TirStmt::Defer { .. } | TirStmt::With(_) | TirStmt::WithCall { .. } | TirStmt::Noop => {
            }
        }
    }

    pub(super) fn named_sret_bytes(
        &self,
        id: DefinitionId,
        types: &BTreeMap<DefinitionId, Ty>,
        alloc_mode: AllocMode,
    ) -> u32 {
        if alloc_mode != AllocMode::Stack || !self.supports_stack_flat() {
            return 0;
        }
        let Some(call) = self.typed.callables.get(&id) else {
            return 0;
        };
        let ret_ty = if types.is_empty() {
            call.result.clone()
        } else {
            self.typed
                .specialize_ty(&call.result, &BTreeMap::new(), types)
        };
        match self.typed.strict_flat_sret_bytes(&ret_ty) {
            Some(b) if b > 0 => b as u32,
            _ => 0,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum AllocMode {
    Gc,
    Arena,
    Stack,
}

#[derive(Clone, PartialEq)]
enum Work {
    ParFork(parallel::Fork),
    Constructor(DefinitionId, usize),
    TagConstructor(String, usize, Span),
    Primitive(DefinitionId, RuntimeOp, usize),
    FloatIntrinsic(DefinitionId, lang_hir::Intrinsic, bool, usize),
    EffectOp {
        id: DefinitionId,
        label: String,
        arity: usize,
    },
    Named {
        id: DefinitionId,
        types: BTreeMap<DefinitionId, Ty>,
        captures: Vec<DefinitionId>,
        statics: BTreeMap<DefinitionId, Value>,
        alloc_mode: AllocMode,
        for_addr_taken: bool,
        caller_strict_flat: bool,
    },
    Closure {
        expr: TirExprId,
        captures: Vec<DefinitionId>,
        types: BTreeMap<DefinitionId, Ty>,
        statics: BTreeMap<DefinitionId, Value>,
        tail_resume_k: Option<DefinitionId>,
        alloc_mode: AllocMode,
    },
    ParThunk {
        expr: TirExprId,
        stored_slot: Option<usize>,
        captures: Vec<DefinitionId>,
        types: BTreeMap<DefinitionId, Ty>,
        statics: BTreeMap<DefinitionId, Value>,
        alloc_mode: AllocMode,
        sret_bytes: u32,
    },
    DeferThunk {
        expr: TirExprId,
        captures: Vec<DefinitionId>,
        types: BTreeMap<DefinitionId, Ty>,
        statics: BTreeMap<DefinitionId, Value>,
        alloc_mode: AllocMode,
    },
    StmtThunk {
        statements: Vec<TirStmtId>,
        span: Span,
        captures: Vec<DefinitionId>,
        types: BTreeMap<DefinitionId, Ty>,
        statics: BTreeMap<DefinitionId, Value>,
        alloc_mode: AllocMode,
    },
    CtlArmAdapter {
        op_arity: usize,
        abort_k_first: bool,
        omit_k: bool,
    },
    TailSccDispatcher {
        members: Vec<TailNode>,
        alloc_mode: AllocMode,
        sret_bytes: u32,
        caller_strict_flat: bool,
    },
}

pub(super) type TailNode = (DefinitionId, BTreeMap<DefinitionId, Ty>);

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) enum ScopeAction {
    // Preserve lexical scope indices when an outer guard is discharged
    // from inside a nested block, loop, or exception handler.
    Disarmed,
    PopHandler(Option<BlockId>),
    LeaveFnHandler,
    AbortDraft(Register),
    ExitArena(Register),
    RestoreArena(Register),
    CommitSplit(Register, Register, Register),
    CommitSysBufSplit(Register, Register, Register),
    UnlockMutex(Register),
    FreeMutex(Register),
    StaticIrqExit(Register),
    Defer {
        function: FunctionId,
        capture_args: Vec<Register>,
        disarm_target: Option<DefinitionId>,
    },
}

#[derive(Clone)]
pub(super) enum RecurSlotKind {
    Value {
        name: Option<String>,
        reg: Register,
        sret_buf: Option<(Register, u32)>,
    },
    Tuple {
        regs: Vec<Register>,
        sret_bufs: Vec<Option<(Register, u32)>>,
    },
    Range {
        single_cursor: bool,
        lo_name: Option<String>,
        hi_name: Option<String>,
        lo_reg: Register,
        hi_reg: Register,
    },
    Iter {
        idx_reg: Register,
        idx_is_small: bool,
    },
}

#[derive(Clone)]
pub(super) struct ForContinueInfo {
    pub(super) idx_reg: Register,
    pub(super) idx_is_small: bool,
    pub(super) fold_sret_buf: Option<(Register, u32)>,
    pub(super) is_fold: bool,
}

#[derive(Clone)]
struct RecurFrame {
    header: BlockId,
    slots: Vec<RecurSlotKind>,
    names: Vec<DefinitionId>,
    scopes: usize,
    break_target: BlockId,
    break_reachable: bool,
    for_continue: Option<ForContinueInfo>,
}

#[derive(Clone)]
pub(super) struct TailJumpTarget {
    pub(super) entry: BlockId,
    pub(super) flat_bufs: Vec<Option<(Register, u32)>>,
}

struct Builder<'b, 'a> {
    global: &'b mut Lowering<'a>,
    function: Function,
    current: Option<BlockId>,
    locals: Locals,
    scopes: Vec<ScopeAction>,
    pads: HashMap<(BlockId, Vec<ScopeAction>), BlockId>,
    traps: Vec<(usize, BlockId)>,
    recurs: Vec<RecurFrame>,
    tail_targets: Vec<(TailNode, TailJumpTarget)>,
    types: BTreeMap<DefinitionId, Ty>,
    statics: BTreeMap<DefinitionId, Value>,
    tail_resume_k: Option<DefinitionId>,
    overlays: Vec<lang_ty::MappedIterationOverlay>,
    inline_return: Option<(BlockId, usize, Vec<DefinitionId>)>,
    arena_depth: usize,
    alloc_mode: AllocMode,
    sret_param: Option<Register>,
    flat_var_bufs: HashMap<DefinitionId, (Register, u32)>,
    mono_chain: Vec<DefinitionId>,
}

impl<'a> Builder<'_, 'a> {
    #[inline]
    pub(super) fn use_stack_flat(&self) -> bool {
        self.alloc_mode == AllocMode::Stack && self.arena_depth == 0
    }
    #[inline]
    pub(super) fn tir(&self) -> &'a TirProgram {
        self.global.tir
    }

    pub(super) fn lookup_type_arguments(&self, span: Span) -> Option<&BTreeMap<DefinitionId, Ty>> {
        self.overlays
            .iter()
            .rev()
            .find_map(|o| o.type_arguments.get(&span))
            .or_else(|| self.global.typed.type_arguments.get(&span))
    }

    pub(super) fn lookup_meta_if(&self, span: Span) -> Option<bool> {
        self.overlays
            .iter()
            .rev()
            .find_map(|o| o.meta_if_decisions.get(&span).copied())
            .or_else(|| {
                self.global
                    .typed
                    .staging
                    .meta_if_decisions
                    .get(&span)
                    .copied()
            })
    }

    pub(super) fn lookup_meta_match(
        &self,
        span: Span,
    ) -> Option<(usize, BTreeMap<DefinitionId, Ty>)> {
        self.overlays
            .iter()
            .rev()
            .find_map(|o| {
                o.meta_match_decisions.get(&span).copied().map(|idx| {
                    let bound = o
                        .meta_match_bindings
                        .get(&span)
                        .cloned()
                        .unwrap_or_default();
                    (idx, bound)
                })
            })
            .or_else(|| {
                self.global
                    .typed
                    .staging
                    .meta_match_decisions
                    .get(&span)
                    .copied()
                    .map(|idx| {
                        let bound = self
                            .global
                            .typed
                            .staging
                            .meta_match_bindings
                            .get(&span)
                            .cloned()
                            .unwrap_or_default();
                        (idx, bound)
                    })
            })
    }

    pub(super) fn lookup_tuple_payload(&self, span: Span) -> Option<usize> {
        self.overlays
            .iter()
            .rev()
            .find_map(|o| o.tuple_payloads.get(&span).copied())
            .or_else(|| self.global.typed.tuple_payloads.get(&span).copied())
    }

    pub(super) fn lookup_packed_tuple_payload(&self, span: Span) -> bool {
        self.overlays
            .iter()
            .rev()
            .any(|o| o.packed_tuple_payloads.contains(&span))
            || self.global.typed.packed_tuple_payloads.contains(&span)
    }

    pub(super) fn lookup_packed_tuple_pattern(&self, span: Span) -> bool {
        self.overlays
            .iter()
            .rev()
            .any(|o| o.packed_tuple_patterns.contains(&span))
            || self.global.typed.packed_tuple_patterns.contains(&span)
    }

    pub(super) fn lookup_rest_pattern_skipped_len(&self, span: Span) -> Option<usize> {
        self.overlays
            .iter()
            .rev()
            .find_map(|o| o.rest_pattern_skipped.get(&span).map(Vec::len))
            .or_else(|| {
                self.global
                    .typed
                    .rest_pattern_skipped
                    .get(&span)
                    .map(Vec::len)
            })
    }

    pub(super) fn lookup_dynamic_target(&self, span: Span) -> Option<DefinitionId> {
        self.overlays
            .iter()
            .rev()
            .find_map(|o| o.dynamic_targets.get(&span).copied())
            .or_else(|| {
                self.global
                    .typed
                    .staging
                    .concrete_dynamic_targets
                    .get(&span)
                    .copied()
            })
            .or_else(|| {
                self.global
                    .typed
                    .eval_dynamic_target(span, &self.statics, &self.types)
                    .ok()
                    .flatten()
            })
    }

    fn register(&mut self) -> Register {
        self.register_typed(MirTy::Any)
    }

    fn register_typed(&mut self, ty: MirTy) -> Register {
        let id = self.function.registers;
        self.function.registers += 1;
        self.function.reg_types.push(ty);
        Register(id)
    }

    fn block(&mut self, count: usize) -> BlockId {
        let id = BlockId(self.function.blocks.len());
        let params = (0..count).map(|_| self.register()).collect();
        self.function.blocks.push(Block {
            params,
            ..Block::default()
        });
        id
    }

    fn params(&self, block: BlockId) -> Vec<Register> {
        self.function
            .blocks
            .get(block.0)
            .unwrap_or_else(|| lang_source::ice!("invalid MIR block"))
            .params
            .clone()
    }

    fn instruction_ty(instruction: &Instruction) -> MirTy {
        match instruction {
            Instruction::Handle(0) | Instruction::StackStore { .. } => MirTy::Unit,
            Instruction::Handle(2 | 6)
            | Instruction::BoolNot(_)
            | Instruction::EqConst { .. }
            | Instruction::FloatCmp { .. }
            | Instruction::F32Cmp { .. } => MirTy::Bool,
            Instruction::Handle(v) if (v & 0b111) == 0b100 => MirTy::Unit,
            Instruction::Handle(_) => MirTy::Any,
            Instruction::I64ToU64(_) => MirTy::IntU64,
            Instruction::U64ToI64(_) => MirTy::IntI64,
            Instruction::ConstSmallInt(_)
            | Instruction::RefineSmallInt(_)
            | Instruction::StaticSlotAddr(_) => MirTy::SmallInt,
            Instruction::ConstU32(_) | Instruction::UnboxU32(_) | Instruction::U32WrapOp { .. } => {
                MirTy::IntU32
            }
            Instruction::ConstI32(_) | Instruction::UnboxI32(_) | Instruction::I32Neg(_) => {
                MirTy::IntI32
            }
            Instruction::U32ToSmallInt(_) | Instruction::I32ToSmallInt(_) => MirTy::SmallInt,
            Instruction::U32BinOp { op, .. } => match op {
                IntBinOp::Eq
                | IntBinOp::Ne
                | IntBinOp::Lt
                | IntBinOp::Le
                | IntBinOp::Gt
                | IntBinOp::Ge => MirTy::Bool,
                _ => MirTy::IntU32,
            },
            Instruction::I32BinOp { op, .. } => match op {
                IntBinOp::Eq
                | IntBinOp::Ne
                | IntBinOp::Lt
                | IntBinOp::Le
                | IntBinOp::Gt
                | IntBinOp::Ge => MirTy::Bool,
                _ => MirTy::IntI32,
            },
            Instruction::U32BitUnary { op, .. } => match op {
                crate::BitUnaryOp::Clz | crate::BitUnaryOp::Ctz | crate::BitUnaryOp::Popcount => {
                    MirTy::SmallInt
                }
                crate::BitUnaryOp::Bswap | crate::BitUnaryOp::RevBits => MirTy::IntU32,
            },
            Instruction::ConstU64(_) | Instruction::UnboxU64(_) | Instruction::U64WrapOp { .. } => {
                MirTy::IntU64
            }
            Instruction::ConstI64(_) | Instruction::UnboxI64(_) | Instruction::I64Neg(_) => {
                MirTy::IntI64
            }
            Instruction::BoxU64(_) | Instruction::BoxI64(_) => MirTy::Int,
            Instruction::U64ToSmallInt(_) | Instruction::I64ToSmallInt(_) => MirTy::SmallInt,
            Instruction::U64BinOp { op, .. } => match op {
                IntBinOp::Eq
                | IntBinOp::Ne
                | IntBinOp::Lt
                | IntBinOp::Le
                | IntBinOp::Gt
                | IntBinOp::Ge => MirTy::Bool,
                _ => MirTy::IntU64,
            },
            Instruction::I64BinOp { op, .. } => match op {
                IntBinOp::Eq
                | IntBinOp::Ne
                | IntBinOp::Lt
                | IntBinOp::Le
                | IntBinOp::Gt
                | IntBinOp::Ge => MirTy::Bool,
                _ => MirTy::IntI64,
            },
            Instruction::U64BitUnary { op, .. } => match op {
                crate::BitUnaryOp::Clz | crate::BitUnaryOp::Ctz | crate::BitUnaryOp::Popcount => {
                    MirTy::SmallInt
                }
                crate::BitUnaryOp::Bswap | crate::BitUnaryOp::RevBits => MirTy::IntU64,
            },
            Instruction::RawU64(_) => MirTy::RawU64,
            Instruction::BitcastF64ToU64(_) | Instruction::BitcastF32ToU32(_) => MirTy::IntU64,
            Instruction::FunctionAddress(_) => MirTy::RawFnPtr,
            Instruction::Environment => MirTy::Obj,
            Instruction::Integer(_) => MirTy::Int,
            Instruction::Float(_) | Instruction::BoxF64(_) => MirTy::F64,
            Instruction::FloatConst(_)
            | Instruction::UnboxF64(_)
            | Instruction::BitcastU64ToF64(_)
            | Instruction::F32ToF64(_)
            | Instruction::FloatBinOp { .. }
            | Instruction::FloatUnaryOp { .. }
            | Instruction::IntToF64(_) => MirTy::RawF64,
            Instruction::BoxF32(_) => MirTy::F32,
            Instruction::F32Const(_)
            | Instruction::UnboxF32(_)
            | Instruction::F32BinOp { .. }
            | Instruction::F32UnaryOp { .. }
            | Instruction::IntToF32(_)
            | Instruction::F64ToF32(_)
            | Instruction::BitcastU32ToF32(_) => MirTy::RawF32,
            Instruction::Text(_) | Instruction::StaticText(_) => MirTy::Str,
            Instruction::Bytes(_) | Instruction::StaticBytes(_) => MirTy::Bytes,
            Instruction::IntBinOp { op, .. } => op.result_ty(),
            Instruction::IntUnaryOp { .. } | Instruction::StackLoad(_) => MirTy::Any,
            Instruction::StackArrayInit { .. } => MirTy::Array,
            Instruction::StackCompositeInit { kind, .. } => match kind {
                crate::StackCompositeKind::Tag => MirTy::Sum,
                crate::StackCompositeKind::Record
                | crate::StackCompositeKind::Tuple
                | crate::StackCompositeKind::ScopedEnvironment(_) => MirTy::Obj,
            },
            Instruction::StackSretBuf(_) => MirTy::RawU64,
            Instruction::RuntimeCall { op, .. } => match op {
                RuntimeOp::IsTagId
                | RuntimeOp::BytesEq
                | RuntimeOp::StrStartsWith
                | RuntimeOp::StrEndsWith
                | RuntimeOp::StrContains => MirTy::Bool,
                RuntimeOp::BytesCmp => MirTy::SmallInt,
                RuntimeOp::F64Literal => MirTy::F64,
                RuntimeOp::ToF32 => MirTy::F32,
                RuntimeOp::F64RemRaw
                | RuntimeOp::ToF64Raw
                | RuntimeOp::MathRoundRaw
                | RuntimeOp::MathPowRaw
                | RuntimeOp::MathExpRaw
                | RuntimeOp::MathLnRaw
                | RuntimeOp::MathSinRaw
                | RuntimeOp::MathCosRaw
                | RuntimeOp::MathTanRaw
                | RuntimeOp::MathAtan2Raw
                | RuntimeOp::MathAsinRaw
                | RuntimeOp::MathAcosRaw
                | RuntimeOp::MathAtanRaw
                | RuntimeOp::MathLog2Raw
                | RuntimeOp::MathLog10Raw
                | RuntimeOp::MathHypotRaw
                | RuntimeOp::MathSinhRaw
                | RuntimeOp::MathCoshRaw
                | RuntimeOp::MathTanhRaw
                | RuntimeOp::MathFmaRaw => MirTy::RawF64,
                RuntimeOp::F32RemRaw
                | RuntimeOp::ToF32Raw
                | RuntimeOp::MathRoundF32Raw
                | RuntimeOp::MathPowF32Raw
                | RuntimeOp::MathExpF32Raw
                | RuntimeOp::MathLnF32Raw
                | RuntimeOp::MathSinF32Raw
                | RuntimeOp::MathCosF32Raw
                | RuntimeOp::MathTanF32Raw
                | RuntimeOp::MathAtan2F32Raw
                | RuntimeOp::MathAsinF32Raw
                | RuntimeOp::MathAcosF32Raw
                | RuntimeOp::MathAtanF32Raw
                | RuntimeOp::MathLog2F32Raw
                | RuntimeOp::MathLog10F32Raw
                | RuntimeOp::MathHypotF32Raw
                | RuntimeOp::MathSinhF32Raw
                | RuntimeOp::MathCoshF32Raw
                | RuntimeOp::MathTanhF32Raw
                | RuntimeOp::MathFmaF32Raw => MirTy::RawF32,
                RuntimeOp::ArrayNew
                | RuntimeOp::ArrayWithCapacity
                | RuntimeOp::F64ArrayNew
                | RuntimeOp::F64ArrayWithCapacity
                | RuntimeOp::Raw64ArrayNew
                | RuntimeOp::Raw64ArrayWithCapacity
                | RuntimeOp::ArenaArrayNew
                | RuntimeOp::ArenaArrayWithCapacity
                | RuntimeOp::ArenaF64ArrayNew
                | RuntimeOp::ArenaF64ArrayWithCapacity
                | RuntimeOp::ArenaRaw64ArrayNew
                | RuntimeOp::ArenaRaw64ArrayWithCapacity
                | RuntimeOp::ArraySplitView
                | RuntimeOp::SliceViewFromBytes
                | RuntimeOp::SliceViewFromSysBuf => MirTy::Array,
                RuntimeOp::MapNew | RuntimeOp::MapWithCapacity => MirTy::Map,
                RuntimeOp::Closure => MirTy::Closure,
                RuntimeOp::Tag1
                | RuntimeOp::Tag2
                | RuntimeOp::Tag3
                | RuntimeOp::Tag4
                | RuntimeOp::TagNNew
                | RuntimeOp::ArenaTagNew => MirTy::Sum,
                RuntimeOp::Record0
                | RuntimeOp::Record1
                | RuntimeOp::Record2
                | RuntimeOp::Record3
                | RuntimeOp::Record4
                | RuntimeOp::RecordNew
                | RuntimeOp::ArenaRecordNew
                | RuntimeOp::Tuple1
                | RuntimeOp::Tuple2
                | RuntimeOp::Tuple3
                | RuntimeOp::Tuple4
                | RuntimeOp::TupleNew
                | RuntimeOp::ArenaTupleNew => MirTy::Obj,
                RuntimeOp::Print
                | RuntimeOp::Eprint
                | RuntimeOp::TimeSleepMs
                | RuntimeOp::ArraySetProved
                | RuntimeOp::F64ArraySetProved
                | RuntimeOp::Raw64ArraySetProved
                | RuntimeOp::ArenaScopeAbort
                | RuntimeOp::ArenaInRegionExit
                | RuntimeOp::SysBufFree
                | RuntimeOp::SysBufSet
                | RuntimeOp::SysBufSetF64
                | RuntimeOp::SysBufSetWord
                | RuntimeOp::SysBufFill
                | RuntimeOp::SysBufFillF64
                | RuntimeOp::SysArenaFree
                | RuntimeOp::ArraySplitCommit
                | RuntimeOp::SysBufSplitCommit
                | RuntimeOp::SyncFence
                | RuntimeOp::AtomicFree
                | RuntimeOp::AtomicStore8
                | RuntimeOp::AtomicStore32
                | RuntimeOp::AtomicStore64
                | RuntimeOp::AtomicFence
                | RuntimeOp::SysMmioWriteU8
                | RuntimeOp::SysMmioWriteU16
                | RuntimeOp::SysMmioWriteU32
                | RuntimeOp::StaticIrqExit
                | RuntimeOp::StaticCriticalSet
                | RuntimeOp::MutexUnlock
                | RuntimeOp::MutexSet
                | RuntimeOp::MutexFree
                | RuntimeOp::ChanCloseTx
                | RuntimeOp::ChanCloseRx
                | RuntimeOp::SharedCellStore
                | RuntimeOp::ConcSimExit
                | RuntimeOp::ConcHostExit
                | RuntimeOp::ConcScopeExit
                | RuntimeOp::ConcSleepMs
                | RuntimeOp::ConcYield
                | RuntimeOp::ConcNotifyNotifyAll
                | RuntimeOp::ConcNotifyClose
                | RuntimeOp::AioWait
                | RuntimeOp::AioCancel => MirTy::Unit,
                RuntimeOp::ArenaTakeOom
                | RuntimeOp::SysBufCopyFrom
                | RuntimeOp::SysBufCopyWithin
                | RuntimeOp::SysBufEqual
                | RuntimeOp::SysBufResize
                | RuntimeOp::SysBufResizeF64
                | RuntimeOp::AtomicCas8
                | RuntimeOp::AtomicCas32
                | RuntimeOp::AtomicCas64
                | RuntimeOp::StaticRingPush
                | RuntimeOp::MutexTryLock
                | RuntimeOp::SharedCellCas => MirTy::Bool,
                RuntimeOp::AtomicLoad8
                | RuntimeOp::AtomicLoad32
                | RuntimeOp::AtomicLoad64
                | RuntimeOp::AtomicSwap8
                | RuntimeOp::AtomicSwap32
                | RuntimeOp::AtomicSwap64
                | RuntimeOp::AtomicFetchAdd8
                | RuntimeOp::AtomicFetchAdd32
                | RuntimeOp::AtomicFetchAdd64
                | RuntimeOp::AtomicFetchSub8
                | RuntimeOp::AtomicFetchSub32
                | RuntimeOp::AtomicFetchSub64 => MirTy::IntU64,
                RuntimeOp::StaticCriticalAddr => MirTy::Obj,
                RuntimeOp::TimeNowMs
                | RuntimeOp::TimeNowNs
                | RuntimeOp::TimeUnixMs
                | RuntimeOp::TimeUnixNs
                | RuntimeOp::TimeLocalOffsetSec
                | RuntimeOp::Len
                | RuntimeOp::SysBufAlloc
                | RuntimeOp::SysBufAllocF64
                | RuntimeOp::SysBufSplitView
                | RuntimeOp::SysBufLen
                | RuntimeOp::SysArenaNew
                | RuntimeOp::SysArenaUsed
                | RuntimeOp::SysArenaCap
                | RuntimeOp::ArenaFixedEnter
                | RuntimeOp::ArenaCurrent
                | RuntimeOp::ArenaInRegionEnter
                | RuntimeOp::SysWriteBuf
                | RuntimeOp::SysReadBuf
                | RuntimeOp::SysFdOpen
                | RuntimeOp::SysFdClose
                | RuntimeOp::SysFdPoll
                | RuntimeOp::SysFdSetNonblocking
                | RuntimeOp::SysFdPollMany
                | RuntimeOp::SysFdIoctl
                | RuntimeOp::SysFdSync
                | RuntimeOp::SysFdDatasync
                | RuntimeOp::SysFdIoctlBytes
                | RuntimeOp::SysFdSeek
                | RuntimeOp::SysFdReadAt
                | RuntimeOp::SysFdWriteAt
                | RuntimeOp::SysFdTruncate
                | RuntimeOp::SysFdSize
                | RuntimeOp::SysMmapFd
                | RuntimeOp::SysMunmap
                | RuntimeOp::SysMmapLen
                | RuntimeOp::SysMmapReadInto
                | RuntimeOp::SysMmapWriteFrom
                | RuntimeOp::SysRandomFill
                | RuntimeOp::SysStrCopyBytes
                | RuntimeOp::SysFormatF64
                | RuntimeOp::SysFormatF32
                | RuntimeOp::SysMmioReadU8
                | RuntimeOp::SysMmioReadU16
                | RuntimeOp::SysMmioReadU32
                | RuntimeOp::StaticIrqEnter
                | RuntimeOp::StaticRingPop
                | RuntimeOp::StaticRingLen
                | RuntimeOp::SysClzU32
                | RuntimeOp::SysCtzU32
                | RuntimeOp::SysPopcountU32
                | RuntimeOp::AtomicInitStack8
                | RuntimeOp::AtomicInitStack32
                | RuntimeOp::AtomicInitStack64
                | RuntimeOp::AtomicAlloc8
                | RuntimeOp::AtomicAlloc32
                | RuntimeOp::AtomicAlloc64
                | RuntimeOp::ParAvailable
                | RuntimeOp::MutexNew
                | RuntimeOp::ChanNew
                | RuntimeOp::ChanSend
                | RuntimeOp::ChanRecv
                | RuntimeOp::SharedCellNew
                | RuntimeOp::ConcSimEnter
                | RuntimeOp::ConcHostEnter
                | RuntimeOp::ConcClockMs
                | RuntimeOp::ConcClockNs
                | RuntimeOp::ConcScopeEnter
                | RuntimeOp::ConcSpawn
                | RuntimeOp::ConcRace
                | RuntimeOp::ConcRaceAny
                | RuntimeOp::ConcWaitFd
                | RuntimeOp::ConcNotifyNew
                | RuntimeOp::ConcNotifyEpoch
                | RuntimeOp::ConcNotifyWaitSince
                | RuntimeOp::ProcSignalEnter
                | RuntimeOp::AioSubmitRead
                | RuntimeOp::AioSubmitWrite
                | RuntimeOp::AioFinish => MirTy::SmallInt,
                _ => {
                    if op.meta().ret == AbiTy::F64 {
                        MirTy::RawF64
                    } else {
                        MirTy::Any
                    }
                }
            },
        }
    }

    fn instruction_at(&mut self, block: BlockId, instruction: Instruction) -> Register {
        let value = self.register_typed(Self::instruction_ty(&instruction));
        self.function
            .blocks
            .get_mut(block.0)
            .unwrap_or_else(|| lang_source::ice!("invalid MIR block"))
            .instructions
            .push((value, instruction));
        value
    }

    fn instruction(&mut self, instruction: Instruction) -> Register {
        if let Some(block) = self.current {
            self.instruction_at(block, instruction)
        } else {
            self.register_typed(Self::instruction_ty(&instruction))
        }
    }

    fn term_at(&mut self, block: BlockId, term: Terminator) {
        self.function
            .blocks
            .get_mut(block.0)
            .unwrap_or_else(|| lang_source::ice!("invalid MIR block"))
            .terminator = Some(term);
    }

    fn terminate(&mut self, term: Terminator) {
        if let Some(block) = self.current.take() {
            self.term_at(block, term);
        }
    }

    fn unit(&mut self) -> Register {
        self.instruction(Instruction::Handle(0))
    }

    fn boolean(&mut self, value: bool) -> Register {
        self.instruction(Instruction::Handle(if value { 6 } else { 2 }))
    }

    fn string(&mut self, value: &str) -> Register {
        self.instruction(Instruction::Text(value.as_bytes().into()))
    }

    fn integer(&mut self, value: &str) -> Register {
        if let Ok(number) = value.parse::<i64>()
            && ((i64::MIN >> 1)..=(i64::MAX >> 1)).contains(&number)
        {
            return self.instruction(Instruction::ConstSmallInt(number));
        }
        if let Ok(u) = value.parse::<u64>() {
            let raw = self.instruction(Instruction::ConstU64(u));
            return self.instruction(Instruction::BoxU64(raw));
        }
        if let Ok(i) = value.parse::<i64>() {
            let raw = self.instruction(Instruction::ConstI64(i));
            return self.instruction(Instruction::BoxI64(raw));
        }
        self.instruction(Instruction::Integer(value.as_bytes().into()))
    }

    fn unsupported(&self, span: Span, feature: &str) -> Diagnostic {
        Diagnostic::unsupported_at(span, format!("native lowering does not support {feature}"))
    }

    fn invoke(&mut self, target: Target, arguments: Vec<Register>, cleanup: bool) -> Register {
        let Some(block) = self.current else {
            return self.register();
        };
        let normal = self.block(1);
        let unwind = self.unwind_pad();
        self.term_at(
            block,
            Terminator::Invoke {
                target,
                arguments,
                normal,
                unwind,
                cleanup,
                keep_result: true,
            },
        );
        self.current = Some(normal);
        self.params(normal)
            .first()
            .copied()
            .unwrap_or_else(|| lang_source::ice!("invoke normal block has no result param"))
    }

    fn runtime(&mut self, op: RuntimeOp, arguments: Vec<Register>) -> Register {
        if op.is_straight_line() {
            return self.instruction(Instruction::RuntimeCall { op, arguments });
        }
        let result = self.invoke(Target::Runtime(op), arguments, false);
        let ty = match op {
            RuntimeOp::ClosureAddress => Some(MirTy::RawFnPtr),
            RuntimeOp::Len
            | RuntimeOp::TimeNowMs
            | RuntimeOp::TimeNowNs
            | RuntimeOp::ArenaScopeEnter
            | RuntimeOp::ArenaScopedEnter => Some(MirTy::SmallInt),
            RuntimeOp::ArrayWithCapacity
            | RuntimeOp::F64ArrayWithCapacity
            | RuntimeOp::Raw64ArrayWithCapacity
            | RuntimeOp::ArenaArrayNew
            | RuntimeOp::ArenaArrayWithCapacity
            | RuntimeOp::ArenaF64ArrayNew
            | RuntimeOp::ArenaF64ArrayWithCapacity
            | RuntimeOp::ArenaRaw64ArrayNew
            | RuntimeOp::ArenaRaw64ArrayWithCapacity => Some(MirTy::Array),
            RuntimeOp::ArenaRecordNew | RuntimeOp::ArenaTupleNew => Some(MirTy::Obj),
            RuntimeOp::ArenaTagNew => Some(MirTy::Sum),
            _ if op.meta().ret == AbiTy::F64 => Some(MirTy::RawF64),
            _ if op.meta().ret == AbiTy::F32 => Some(MirTy::RawF32),
            _ => None,
        };
        if let Some(ty) = ty
            && let Some(slot) = self.function.reg_types.get_mut(result.0)
        {
            *slot = ty;
        }
        result
    }

    /// Resolves the concrete type of `expr`, falling back through `TirExpr::Transparent`
    /// (`as` / `._`) when the outer node recorded `Ty::Unknown` during generic checking while
    /// the inner expression holds a `Ty::Param` now instantiated in `self.types`.
    pub(super) fn expr_ty(&self, expr: TirExprId) -> Option<Ty> {
        let mut cur = expr;
        let mut peeled = 0usize;
        loop {
            let node = self.tir().expr(cur);
            if let Some(ty) = node.ty.as_ref() {
                let c = self.concrete(ty);
                if c != Ty::Unknown {
                    return Some(if peeled > 0 {
                        self.unwrap_nominal_ty(&c)
                    } else {
                        c
                    });
                }
            }
            if let lang_ty::tir::TirExpr::Transparent(inner) = node.kind {
                cur = inner;
                peeled += 1;
            } else {
                return node.ty.as_ref().map(|t| self.concrete(t));
            }
        }
    }

    pub(super) fn is_f64_ty(&self, ty: Option<&Ty>) -> bool {
        let Some(ty) = ty else {
            return false;
        };
        self.concrete(ty).erased_base() == Ty::F64
    }

    pub(super) fn is_f64_expr(&self, expr: TirExprId) -> bool {
        self.is_f64_ty(self.expr_ty(expr).as_ref())
    }

    pub(super) fn is_f32_ty(&self, ty: Option<&Ty>) -> bool {
        let Some(ty) = ty else {
            return false;
        };
        self.concrete(ty).erased_base() == Ty::F32
    }

    pub(super) fn is_f32_expr(&self, expr: TirExprId) -> bool {
        self.is_f32_ty(self.expr_ty(expr).as_ref())
    }

    pub(super) fn is_f64_array_ty(&self, ty: Option<&Ty>) -> bool {
        let Some(ty) = ty else {
            return false;
        };
        matches!(
            self.concrete(ty).erased_base(),
            Ty::Array(elem) if elem.ty.erased_base() == Ty::F64
        )
    }

    pub(super) fn is_f64_array_expr(&self, expr: TirExprId) -> bool {
        self.is_f64_array_ty(self.expr_ty(expr).as_ref())
    }

    pub(super) fn ty_int_bounds(&self, ty: Option<&Ty>) -> Option<(i128, i128)> {
        let concrete = self.concrete(ty?);
        match &concrete {
            Ty::Literal(Value::Int(n)) => num_traits::ToPrimitive::to_i128(n).map(|v| (v, v)),
            Ty::Refined(base, refs) if matches!(base.as_ref(), Ty::Int) => {
                let mut lo = i128::MIN;
                let mut hi = i128::MAX;
                let mut bounded = false;
                for r in refs {
                    if let lang_ty::TypeRefinement::IntRange {
                        lo: rlo,
                        hi: rhi,
                        inclusive,
                    } = r
                    {
                        if let Some(lang_ty::BoundExpr::Const(v)) = rlo {
                            lo = lo.max(*v);
                            bounded = true;
                        }
                        if let Some(lang_ty::BoundExpr::Const(v)) = rhi {
                            hi = hi.min(if *inclusive { *v } else { v.saturating_sub(1) });
                            bounded = true;
                        }
                    }
                }
                (bounded && lo <= hi).then_some((lo, hi))
            }
            _ => None,
        }
    }

    pub(super) fn peel_transparent(&self, mut expr: TirExprId) -> TirExprId {
        while let lang_ty::tir::TirExpr::Transparent(inner) = self.tir().expr(expr).kind {
            expr = inner;
        }
        expr
    }

    pub(super) fn expr_int_bounds_of(&self, expr: TirExprId) -> Option<(i128, i128)> {
        let node = self.tir().expr(expr);
        if let Some(&b) = self.global.typed.proofs.expr_int_bounds.get(&node.span) {
            return Some(b);
        }
        if let lang_ty::tir::TirExpr::Lit(Value::Int(n)) = &node.kind {
            return num_traits::ToPrimitive::to_i128(n).map(|v| (v, v));
        }
        self.ty_int_bounds(self.expr_ty(expr).as_ref())
    }

    pub(super) fn expr_prefers_i64(&self, expr: TirExprId) -> bool {
        self.ty_int_bounds(self.expr_ty(expr).as_ref())
            .is_some_and(|(lo, hi)| lo < 0 && hi <= i64::MAX as i128)
    }

    pub(super) fn reg_is_boxed_i64(&self, reg: Register) -> bool {
        self.function.blocks.iter().any(|block| {
            block
                .instructions
                .iter()
                .any(|(dst, inst)| *dst == reg && matches!(inst, Instruction::BoxI64(_)))
        })
    }

    pub(super) fn raw64_int_kind(&self, ty: &Ty) -> Option<crate::StackArrayElem> {
        const SMALL_MIN: i128 = -(1i128 << 62);
        const SMALL_MAX: i128 = (1i128 << 62) - 1;
        let (lo, hi) = self.ty_int_bounds(Some(ty))?;
        if lo >= SMALL_MIN && hi <= SMALL_MAX {
            None
        } else if lo >= 0 && hi <= u64::MAX as i128 {
            Some(crate::StackArrayElem::U64)
        } else if lo >= i64::MIN as i128 && hi <= i64::MAX as i128 {
            Some(crate::StackArrayElem::I64)
        } else {
            None
        }
    }

    pub(super) fn raw64_array_elem_ty(&self, ty: Option<&Ty>) -> Option<crate::StackArrayElem> {
        let ty = ty?;
        let concrete = self.concrete(ty);
        let Ty::Array(elem) = concrete.base_ty() else {
            return None;
        };
        self.raw64_int_kind(&elem.ty)
    }

    pub(super) fn raw64_array_elem_expr(&self, expr: TirExprId) -> Option<crate::StackArrayElem> {
        self.raw64_array_elem_ty(self.expr_ty(expr).as_ref())
    }

    pub(super) fn packed_small_int_elem_ty(
        &self,
        ty: Option<&Ty>,
    ) -> Option<crate::StackArrayElem> {
        let ty = ty?;
        let concrete = self.concrete(ty);
        let Ty::Array(elem) = concrete.base_ty() else {
            return None;
        };
        if elem.ty.erased_base() == Ty::F32 {
            return Some(crate::StackArrayElem::F32);
        }
        let (lo, hi) = self.ty_int_bounds(Some(&elem.ty))?;
        if lo >= 0 && hi <= u8::MAX as i128 {
            Some(crate::StackArrayElem::U8)
        } else if lo >= i8::MIN as i128 && hi <= i8::MAX as i128 {
            Some(crate::StackArrayElem::I8)
        } else if lo >= 0 && hi <= u16::MAX as i128 {
            Some(crate::StackArrayElem::U16)
        } else if lo >= i16::MIN as i128 && hi <= i16::MAX as i128 {
            Some(crate::StackArrayElem::I16)
        } else if lo >= 0 && hi <= u32::MAX as i128 {
            Some(crate::StackArrayElem::U32)
        } else if lo >= i32::MIN as i128 && hi <= i32::MAX as i128 {
            Some(crate::StackArrayElem::I32)
        } else {
            None
        }
    }

    pub(super) fn is_generic_array_ty(&self, ty: Option<&Ty>) -> bool {
        let Some(ty) = ty else {
            return false;
        };
        self.raw64_array_elem_ty(Some(ty)).is_none()
            && matches!(
                self.concrete(ty).erased_base(),
                Ty::Array(elem) if elem.ty.erased_base() != Ty::F64
            )
    }

    pub(super) fn is_generic_array_expr(&self, expr: TirExprId) -> bool {
        self.is_generic_array_ty(self.expr_ty(expr).as_ref())
    }

    pub(super) fn sys_buf_elem_kind_ty(&self, ty: Option<&Ty>) -> Option<ops::SysBufElemKind> {
        let ty = ty?;
        let concrete_outer = self.concrete(ty);
        match concrete_outer.base_ty() {
            Ty::Adt(adt) if self.global.typed.hir.is_sys_buffer(adt.definition) => {
                let Some(lang_ty::GenericValue::Type(elem_ty)) = adt.arguments.first() else {
                    return Some(ops::SysBufElemKind::Scalar);
                };
                let unwrapped = self.unwrap_nominal_ty(elem_ty);
                if unwrapped.base_ty() == &Ty::F64 {
                    return Some(ops::SysBufElemKind::F64);
                }
                match self.raw64_int_kind(&unwrapped) {
                    Some(crate::StackArrayElem::U64) => return Some(ops::SysBufElemKind::RawU64),
                    Some(crate::StackArrayElem::I64) => return Some(ops::SysBufElemKind::RawI64),
                    _ => {}
                }
                if let Ty::Record(fields, false) = unwrapped.base_ty()
                    && !fields.is_empty()
                {
                    let spec = fields
                        .iter()
                        .map(|(k, m)| (k.clone(), self.concrete(&m.ty).base_ty() == &Ty::F64))
                        .collect();
                    return Some(ops::SysBufElemKind::FlatRecord(spec));
                }
                Some(ops::SysBufElemKind::Scalar)
            }
            _ => None,
        }
    }

    pub(super) fn sys_buf_elem_kind_expr(&self, expr: TirExprId) -> Option<ops::SysBufElemKind> {
        self.sys_buf_elem_kind_ty(self.expr_ty(expr).as_ref())
    }

    fn draft(&mut self, operation: DraftOp, arguments: Vec<Register>) -> Register {
        self.invoke(Target::Draft(operation), arguments, false)
    }

    fn collection(&mut self, expression: TirExprId) -> Result<Register> {
        self.expr(expression)
    }

    fn unwind_pad(&mut self) -> BlockId {
        let &(depth, end) = self
            .traps
            .last()
            .unwrap_or_else(|| lang_source::ice!("native function has no panic target"));
        let scopes = self.scopes.get(depth..).unwrap_or_default().to_vec();
        if let Some(&block) = self.pads.get(&(end, scopes.clone())) {
            return block;
        }
        let mut next = end;
        for action in &scopes {
            let (target, arguments, cleanup) = match action.clone() {
                ScopeAction::Disarmed => continue,
                ScopeAction::PopHandler(_) => {
                    (Target::Runtime(RuntimeOp::HandlerPop), Vec::new(), false)
                }
                ScopeAction::LeaveFnHandler => (
                    Target::Runtime(RuntimeOp::HandlerLeaveFn),
                    Vec::new(),
                    false,
                ),
                ScopeAction::AbortDraft(draft) => {
                    (Target::Draft(DraftOp::Abort), vec![draft], true)
                }
                ScopeAction::ExitArena(token) => (
                    Target::Runtime(RuntimeOp::ArenaScopeAbort),
                    vec![token],
                    true,
                ),
                ScopeAction::RestoreArena(prev) => (
                    Target::Runtime(RuntimeOp::ArenaInRegionExit),
                    vec![prev],
                    true,
                ),
                ScopeAction::CommitSplit(arr, view, offset) => (
                    Target::Runtime(RuntimeOp::ArraySplitCommit),
                    vec![arr, view, offset],
                    true,
                ),
                ScopeAction::CommitSysBufSplit(buf, view, offset) => (
                    Target::Runtime(RuntimeOp::SysBufSplitCommit),
                    vec![buf, view, offset],
                    true,
                ),
                ScopeAction::UnlockMutex(m) => {
                    (Target::Runtime(RuntimeOp::MutexUnlock), vec![m], true)
                }
                ScopeAction::FreeMutex(m) => (Target::Runtime(RuntimeOp::MutexFree), vec![m], true),
                ScopeAction::StaticIrqExit(state) => {
                    (Target::Runtime(RuntimeOp::StaticIrqExit), vec![state], true)
                }
                ScopeAction::Defer {
                    function,
                    capture_args,
                    ..
                } => (Target::Function(function), capture_args, true),
            };
            let block = self.block(0);
            self.term_at(
                block,
                Terminator::Invoke {
                    target,
                    arguments,
                    normal: next,
                    unwind: next,
                    cleanup,
                    keep_result: false,
                },
            );
            next = block;
        }
        self.pads.insert((end, scopes), next);
        next
    }

    fn unwind_scopes_to(&mut self, depth: usize) {
        while self.scopes.len() > depth {
            if let Some(action) = self.scopes.pop() {
                match action {
                    ScopeAction::Disarmed => continue,
                    ScopeAction::PopHandler(_) => {
                        self.runtime(RuntimeOp::HandlerPop, Vec::new());
                    }
                    ScopeAction::LeaveFnHandler => {
                        self.runtime(RuntimeOp::HandlerLeaveFn, Vec::new());
                    }
                    ScopeAction::AbortDraft(draft) => {
                        self.draft(DraftOp::Abort, vec![draft]);
                    }
                    ScopeAction::ExitArena(token) => {
                        self.runtime(RuntimeOp::ArenaScopeAbort, vec![token]);
                    }
                    ScopeAction::RestoreArena(prev) => {
                        self.runtime(RuntimeOp::ArenaInRegionExit, vec![prev]);
                    }
                    ScopeAction::CommitSplit(arr, view, offset) => {
                        self.runtime(RuntimeOp::ArraySplitCommit, vec![arr, view, offset]);
                    }
                    ScopeAction::CommitSysBufSplit(buf, view, offset) => {
                        self.runtime(RuntimeOp::SysBufSplitCommit, vec![buf, view, offset]);
                    }
                    ScopeAction::UnlockMutex(m) => {
                        self.runtime(RuntimeOp::MutexUnlock, vec![m]);
                    }
                    ScopeAction::FreeMutex(m) => {
                        self.runtime(RuntimeOp::MutexFree, vec![m]);
                    }
                    ScopeAction::StaticIrqExit(state) => {
                        self.runtime(RuntimeOp::StaticIrqExit, vec![state]);
                    }
                    ScopeAction::Defer {
                        function,
                        capture_args,
                        ..
                    } => {
                        self.invoke(Target::Function(function), capture_args, false);
                    }
                }
            }
        }
    }

    pub(super) fn disarm_linear_defer(&mut self, def_id: DefinitionId) {
        for action in &mut self.scopes {
            if matches!(action, ScopeAction::Defer { disarm_target: Some(id), .. } if *id == def_id)
            {
                *action = ScopeAction::Disarmed;
            }
        }
    }

    pub(super) fn disarm_consumed_expr(&mut self, expr_id: TirExprId) {
        let peeled = self.peel_transparent(expr_id);
        let node = self.tir().expr(peeled);
        if let lang_ty::tir::TirExpr::Path { def: Some(id), .. } = &node.kind {
            let is_linear = node
                .ty
                .as_ref()
                .is_some_and(|t| self.global.typed.is_must_consume(&self.concrete(t)));
            if is_linear {
                self.disarm_linear_defer(*id);
            }
        }
    }

    pub(super) fn disarm_consumed_args(&mut self, args: &[lang_ty::tir::TirArg]) {
        for arg in args {
            if !matches!(
                arg.mode,
                lang_syntax::syntax::Mode::Ref
                    | lang_syntax::syntax::Mode::Mut
                    | lang_syntax::syntax::Mode::Shared
            ) {
                self.disarm_consumed_expr(arg.value);
            }
        }
    }

    pub(super) fn merge_branch_scopes(
        &mut self,
        pre_branch: Vec<ScopeAction>,
        reaching: &[Vec<ScopeAction>],
    ) {
        if reaching.is_empty() {
            self.scopes = pre_branch;
            return;
        }
        self.scopes = pre_branch;
        for (slot, action) in self.scopes.iter_mut().enumerate() {
            if matches!(
                action,
                ScopeAction::Defer {
                    disarm_target: Some(_),
                    ..
                }
            ) && reaching
                .iter()
                .all(|branch| matches!(branch.get(slot), Some(ScopeAction::Disarmed)))
            {
                *action = ScopeAction::Disarmed;
            }
        }
    }
}
