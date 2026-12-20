mod builtins;
mod calls;
mod closures;
mod control;
mod effects;
mod expr;
mod loops;
mod ops;
mod pattern;
mod slice;
mod work;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use lang_abi::ops::AbiTy;
use lang_hir::{DefinitionId, DefinitionKind, Resolution};
use lang_source::{
    diag::Diagnostic,
    span::{FileId, Span},
};
use lang_syntax::syntax::{
    Argument, Ast, Expr, ExprId, Function as SyntaxFunction, Handler, Member, Name, Pattern,
    PatternId, StmtId, StmtKind, StringPart, Transfer,
};
use lang_ty::{self as ty, Ty, TypedProgram, Value};

use self::work::build_test_dispatch;
use super::{
    Block, BlockId, DraftOp, FloatBinOp, FloatCmpOp, FloatUnaryOp, Function, FunctionId,
    Instruction, IntBinOp, IntLowering, IntUnaryOp, ManagedInt, MirTy, Program, Register,
    RuntimeOp, SourceLocEntry, Target, Terminator,
};

type Result<T> = std::result::Result<T, Diagnostic>;
type Locals = BTreeMap<DefinitionId, Register>;

enum NativeBody<'a> {
    Expression(ExprId),
    Statements(Vec<StmtId>),
    CtlArmAdapter {
        op_arity: usize,
        abort_k_first: bool,
        omit_k: bool,
    },
    Accessor(&'a [(bool, Member)]),
    Constructor(&'a str, usize),
    Primitive(RuntimeOp, usize),
    EffectOp(DefinitionId, String, usize),
}

pub(super) fn lower(typed: &TypedProgram) -> Result<Program> {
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
    let reserved_tags: Vec<String> = ["None", "Some", "Ok", "Err", "Set"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    let tag_index: HashMap<String, u32> = reserved_tags
        .iter()
        .enumerate()
        .map(|(i, s)| (s.clone(), i as u32))
        .collect();
    let mut lowering = Lowering {
        typed,
        queued: Vec::new(),
        named_index: HashMap::new(),
        ctor_index: HashMap::new(),
        prim_index: HashMap::new(),
        effect_op_index: HashMap::new(),
        closure_index: HashMap::new(),
        defer_index: HashMap::new(),
        stmt_thunk_index: HashMap::new(),
        adapter_index: HashMap::new(),
        used_symbols: HashSet::new(),
        source_locs: Vec::new(),
        rodata: Vec::new(),
        rodata_index: HashMap::new(),
        tag_names: reserved_tags,
        tag_index,
        record_shapes: Vec::new(),
        record_shape_index: HashMap::new(),
        effect_ops: HashMap::new(),
        top_level_fns: collect_top_level_functions(typed),
        boxed: captured_slots(typed),
    };
    let entry = lowering.queue(Work::Named(
        entry,
        BTreeMap::new(),
        Vec::new(),
        BTreeMap::new(),
    ));
    let mut functions = Vec::new();
    while let Some(work) = lowering.queued.get(functions.len()).cloned() {
        functions.push(lowering.function(work)?);
    }
    Ok(Program {
        entry,
        functions,
        source_locs: lowering.source_locs,
        rodata: lowering.rodata,
        tag_names: lowering.tag_names,
        record_shapes: lowering.record_shapes,
    })
}

pub(super) fn lower_tests(
    typed: &TypedProgram,
    tests: &[DefinitionId],
) -> Result<super::LoweredTestSuite> {
    let reserved_tags: Vec<String> = ["None", "Some", "Ok", "Err", "Set"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    let tag_index: HashMap<String, u32> = reserved_tags
        .iter()
        .enumerate()
        .map(|(i, s)| (s.clone(), i as u32))
        .collect();
    let mut lowering = Lowering {
        typed,
        queued: Vec::new(),
        named_index: HashMap::new(),
        ctor_index: HashMap::new(),
        prim_index: HashMap::new(),
        effect_op_index: HashMap::new(),
        closure_index: HashMap::new(),
        defer_index: HashMap::new(),
        stmt_thunk_index: HashMap::new(),
        adapter_index: HashMap::new(),
        used_symbols: HashSet::new(),
        source_locs: Vec::new(),
        rodata: Vec::new(),
        rodata_index: HashMap::new(),
        tag_names: reserved_tags,
        tag_index,
        record_shapes: Vec::new(),
        record_shape_index: HashMap::new(),
        effect_ops: HashMap::new(),
        top_level_fns: collect_top_level_functions(typed),
        boxed: captured_slots(typed),
    };
    let mut test_fns = Vec::with_capacity(tests.len());
    for &def_id in tests {
        let fn_id = lowering.queue(Work::Named(
            def_id,
            BTreeMap::new(),
            Vec::new(),
            BTreeMap::new(),
        ));
        test_fns.push(fn_id);
    }
    let mut functions = Vec::new();
    while let Some(work) = lowering.queued.get(functions.len()).cloned() {
        functions.push(lowering.function(work)?);
    }
    let entry = FunctionId(functions.len());
    functions.push(build_test_dispatch(&test_fns));
    Ok(super::LoweredTestSuite {
        program: Program {
            entry,
            functions,
            source_locs: lowering.source_locs,
            rodata: lowering.rodata,
            tag_names: lowering.tag_names,
            record_shapes: lowering.record_shapes,
        },
        test_fns,
    })
}

fn collect_top_level_functions(typed: &TypedProgram) -> HashSet<DefinitionId> {
    fn walk_items(
        typed: &TypedProgram,
        ast: &Ast,
        items: &[StmtId],
        out: &mut HashSet<DefinitionId>,
    ) {
        for &stmt_id in items {
            match &ast.stmt(stmt_id).value.kind {
                StmtKind::Function(fun) => {
                    if let Some(Resolution::Definition(id)) = typed.hir.resolve(fun.name.span) {
                        out.insert(id);
                    }
                }
                StmtKind::Sub { items, .. } => walk_items(typed, ast, items, out),
                _ => {}
            }
        }
    }

    let mut out = HashSet::new();
    for file in typed.hir.files() {
        walk_items(typed, &file.ast, &file.ast.items, &mut out);
    }
    out
}

fn captured_slots(typed: &TypedProgram) -> BTreeSet<DefinitionId> {
    typed.boxed_var_captures.clone()
}

struct Lowering<'a> {
    typed: &'a TypedProgram,
    queued: Vec<Work>,
    named_index: HashMap<DefinitionId, Vec<FunctionId>>,
    ctor_index: HashMap<(DefinitionId, usize), FunctionId>,
    prim_index: HashMap<DefinitionId, FunctionId>,
    effect_op_index: HashMap<(DefinitionId, String), FunctionId>,
    closure_index: HashMap<(FileId, ExprId), Vec<FunctionId>>,
    defer_index: HashMap<(FileId, ExprId), Vec<FunctionId>>,
    stmt_thunk_index: HashMap<(FileId, Span), Vec<FunctionId>>,
    adapter_index: HashMap<(usize, bool, bool), FunctionId>,
    used_symbols: HashSet<String>,
    source_locs: Vec<SourceLocEntry>,
    rodata: Vec<crate::ConstBlob>,
    rodata_index: HashMap<[u8; 32], usize>,
    tag_names: Vec<String>,
    tag_index: HashMap<String, u32>,
    record_shapes: Vec<Vec<(String, bool)>>,
    record_shape_index: HashMap<Vec<(String, bool)>, u32>,
    effect_ops: HashMap<String, u64>,
    top_level_fns: HashSet<DefinitionId>,
    boxed: BTreeSet<DefinitionId>,
}

#[derive(Clone, PartialEq)]
enum Work {
    Constructor(DefinitionId, usize),
    Primitive(DefinitionId, RuntimeOp, usize),
    EffectOp {
        id: DefinitionId,
        label: String,
        arity: usize,
    },
    Named(
        DefinitionId,
        BTreeMap<DefinitionId, Ty>,
        Vec<DefinitionId>,
        BTreeMap<DefinitionId, Value>,
    ),
    Closure {
        file: FileId,
        syntax: ExprId,
        captures: Vec<DefinitionId>,
        types: BTreeMap<DefinitionId, Ty>,
        statics: BTreeMap<DefinitionId, Value>,
        tail_resume_k: Option<DefinitionId>,
    },
    DeferThunk {
        file: FileId,
        syntax: ExprId,
        captures: Vec<DefinitionId>,
        types: BTreeMap<DefinitionId, Ty>,
        statics: BTreeMap<DefinitionId, Value>,
    },
    StmtThunk {
        file: FileId,
        statements: Vec<StmtId>,
        span: Span,
        captures: Vec<DefinitionId>,
        types: BTreeMap<DefinitionId, Ty>,
        statics: BTreeMap<DefinitionId, Value>,
    },
    CtlArmAdapter {
        op_arity: usize,
        abort_k_first: bool,
        omit_k: bool,
    },
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum ScopeAction {
    PopHandler,
    LeaveFnHandler,
    AbortDraft(Register),
    Defer {
        function: FunctionId,
        environment: Register,
    },
}

#[derive(Clone)]
pub(super) enum RecurSlotKind {
    Value {
        name: Option<String>,
        reg: Register,
    },
    Tuple {
        regs: Vec<Register>,
    },
    Range {
        single_cursor: bool,
        lo_name: Option<String>,
        hi_name: Option<String>,
        lo_reg: Register,
        hi_reg: Register,
    },
}

#[derive(Clone)]
struct RecurFrame {
    header: BlockId,
    slots: Vec<RecurSlotKind>,
    names: Vec<DefinitionId>,
    scopes: usize,
}

struct Builder<'b, 'a> {
    global: &'b mut Lowering<'a>,
    file: FileId,
    function: Function,
    current: Option<BlockId>,
    locals: Locals,
    scopes: Vec<ScopeAction>,
    pads: HashMap<(BlockId, Vec<ScopeAction>), BlockId>,
    traps: Vec<(usize, BlockId)>,
    recurs: Vec<RecurFrame>,
    types: BTreeMap<DefinitionId, Ty>,
    statics: BTreeMap<DefinitionId, Value>,
    tail_resume_k: Option<DefinitionId>,
    overlays: Vec<lang_ty::MappedIterationOverlay>,
    inline_return: Option<(BlockId, usize, Vec<DefinitionId>)>,
}

impl<'a> Builder<'_, 'a> {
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

    pub(super) fn lookup_meta_match(&self, span: Span) -> Option<usize> {
        self.overlays
            .iter()
            .rev()
            .find_map(|o| o.meta_match_decisions.get(&span).copied())
            .or_else(|| {
                self.global
                    .typed
                    .staging
                    .meta_match_decisions
                    .get(&span)
                    .copied()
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
    fn ast(&self) -> &'a Ast {
        &self.global.typed.hir.file(self.file).ast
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
            | Instruction::FloatCmp { .. } => MirTy::Bool,
            Instruction::Handle(v) if (v & 0b111) == 0b100 => MirTy::Unit,
            Instruction::Handle(_) => MirTy::Any,
            Instruction::ConstSmallInt(_) => MirTy::SmallInt,
            Instruction::RawU64(_) | Instruction::BitcastF64ToU64(_) => MirTy::RawU64,
            Instruction::FunctionAddress(_) => MirTy::RawFnPtr,
            Instruction::Environment => MirTy::Obj,
            Instruction::Integer(_) => MirTy::Int,
            Instruction::Float(_) | Instruction::BoxF64(_) => MirTy::F64,
            Instruction::FloatConst(_)
            | Instruction::UnboxF64(_)
            | Instruction::FloatBinOp { .. }
            | Instruction::FloatUnaryOp { .. }
            | Instruction::IntToF64(_) => MirTy::RawF64,
            Instruction::Text(_) | Instruction::StaticText(_) => MirTy::Str,
            Instruction::Bytes(_) | Instruction::StaticBytes(_) => MirTy::Bytes,
            Instruction::IntBinOp { op, .. } => op.result_ty(),
            Instruction::IntUnaryOp { .. } | Instruction::StackLoad(_) => MirTy::Any,
            Instruction::RuntimeCall { op, .. } => match op {
                RuntimeOp::IsTagId => MirTy::Bool,
                RuntimeOp::F64Literal => MirTy::F64,
                RuntimeOp::F64RemRaw => MirTy::RawF64,
                RuntimeOp::ArrayNew | RuntimeOp::F64ArrayNew => MirTy::Array,
                RuntimeOp::MapNew => MirTy::Map,
                RuntimeOp::Closure => MirTy::Closure,
                RuntimeOp::Tag1
                | RuntimeOp::Tag2
                | RuntimeOp::Tag3
                | RuntimeOp::Tag4
                | RuntimeOp::TagNNew => MirTy::Sum,
                RuntimeOp::Record0
                | RuntimeOp::Record1
                | RuntimeOp::Record2
                | RuntimeOp::Record3
                | RuntimeOp::Record4
                | RuntimeOp::RecordNew
                | RuntimeOp::Tuple1
                | RuntimeOp::Tuple2
                | RuntimeOp::Tuple3
                | RuntimeOp::Tuple4
                | RuntimeOp::TupleNew => MirTy::Obj,
                RuntimeOp::Print | RuntimeOp::Eprint | RuntimeOp::TimeSleepMs => MirTy::Unit,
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
        if op == RuntimeOp::ClosureAddress
            && let Some(ty) = self.function.reg_types.get_mut(result.0)
        {
            *ty = MirTy::RawFnPtr;
        } else if op == RuntimeOp::Len
            && let Some(ty) = self.function.reg_types.get_mut(result.0)
        {
            *ty = MirTy::SmallInt;
        } else if op.meta().ret == AbiTy::F64
            && let Some(ty) = self.function.reg_types.get_mut(result.0)
        {
            *ty = MirTy::RawF64;
        }
        result
    }

    pub(super) fn is_f64_ty(&self, ty: Option<&Ty>) -> bool {
        let Some(ty) = ty else {
            return false;
        };
        self.concrete(ty).erased_base() == Ty::F64
    }

    pub(super) fn is_f64_expr(&self, expr: ExprId) -> bool {
        self.is_f64_ty(self.global.typed.types.get(&self.ast().expr(expr).span))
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

    pub(super) fn is_f64_array_expr(&self, expr: ExprId) -> bool {
        self.is_f64_array_ty(self.global.typed.types.get(&self.ast().expr(expr).span))
    }

    pub(super) fn is_generic_array_ty(&self, ty: Option<&Ty>) -> bool {
        let Some(ty) = ty else {
            return false;
        };
        matches!(
            self.concrete(ty).erased_base(),
            Ty::Array(elem) if elem.ty.erased_base() != Ty::F64
        )
    }

    pub(super) fn is_generic_array_expr(&self, expr: ExprId) -> bool {
        self.is_generic_array_ty(self.global.typed.types.get(&self.ast().expr(expr).span))
    }

    fn draft(&mut self, operation: DraftOp, arguments: Vec<Register>) -> Register {
        self.invoke(Target::Draft(operation), arguments, false)
    }

    fn collection(&mut self, expression: ExprId) -> Result<Register> {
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
            let block = self.block(0);
            let (target, arguments, cleanup) = match *action {
                ScopeAction::PopHandler => {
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
                ScopeAction::Defer {
                    function,
                    environment,
                } => (
                    Target::FunctionWithEnv {
                        function,
                        environment,
                    },
                    Vec::new(),
                    true,
                ),
            };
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
                    ScopeAction::PopHandler => {
                        self.runtime(RuntimeOp::HandlerPop, Vec::new());
                    }
                    ScopeAction::LeaveFnHandler => {
                        self.runtime(RuntimeOp::HandlerLeaveFn, Vec::new());
                    }
                    ScopeAction::AbortDraft(draft) => {
                        self.draft(DraftOp::Abort, vec![draft]);
                    }
                    ScopeAction::Defer {
                        function,
                        environment,
                    } => {
                        self.invoke(
                            Target::FunctionWithEnv {
                                function,
                                environment,
                            },
                            Vec::new(),
                            false,
                        );
                    }
                }
            }
        }
    }
}
