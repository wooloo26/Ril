#![forbid(unsafe_code)]
#![deny(clippy::indexing_slicing)]

mod builtins;
mod collect;
mod library;
pub use library::Library;
pub mod domain;
mod effects;
mod expansion;
pub use expansion::trace::{MacroExpansion, MacroInput, MacroInputMode};
mod imports;
mod integer;
pub use integer::integer_arithmetic;
pub mod literal;
mod names;
mod prelude;
pub mod resources;
mod template_data;
pub use template_data::{
    ExpressionView, TemplateArgument, TemplateCall, TemplateData, TemplateInput,
    TemplateTypeBindings, TemplateTypes,
};
mod walk;

pub use builtins::{
    BehaviorFlags, MirIntrinsicFlags, PRIMITIVE_FNS, PRIMITIVE_TYPES, PrimitiveSpec,
    PrimitiveTypeSpec, primitive_spec_by_intrinsic,
};
pub use builtins::{stdlib_file_specs, stdlib_module_specs, stdlib_source, stdlib_virtual_path};
pub use collect::{module_key, module_key_with_packages};
pub use effects::StackfulCtlReason;
pub use resources::{
    MAX_PACKAGE_RESOURCE_BYTES, MAX_RESOURCE_FILE_BYTES, ResourceContext,
    default_root_resource_roots, validate_resource_path, verify_case_sensitive_path,
};

use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    path::{Path, PathBuf},
    sync::Arc,
};

use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, SourceFile, Span},
    target::{CompileTarget, TargetCapability},
};

use lang_syntax::{
    lexer::{Kind, Token, Trivia},
    parser::FileKind,
    syntax::{Ast, Name, StmtId, StmtKind, TypeDefinition, Visibility},
};

#[allow(unused_imports)]
use collect::module_name;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ScopeId(usize);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct DefinitionId(usize);

impl DefinitionId {
    /// Synthetic non-HIR placeholder root used only inside scratch solver queries.
    pub const SYNTHETIC: Self = Self(usize::MAX);
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PrimitivePhase {
    Static,
    Runtime,
    Both,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Intrinsic {
    Len,
    Clone,
    ResumeCtl,
    UnwindCtl,
    RecoverPanic,
    TypeName,
    Fields,
    SumCases,
    CompileError,
    MetaAssert,
    MacroInputRun,
    IsTag,
    All,
    Pre,
    ProofLen,
    Panic,
    Print,
    Eprint,
    ReadStdinBytes,
    ReadStdinLine,
    ReadStdinExact,
    EnvArgs,
    EnvVar,
    EnvVars,
    EnvCurrentDir,
    FsReadBytes,
    FsWriteBytes,
    FsReadDir,
    FsMetadata,
    FsCanonicalize,
    FsCreateDirAll,
    FsRemoveFile,
    FsRemoveDirAll,
    FsRename,
    FsMakeTempDir,
    ProcRun,
    ProcExit,
    ProcSpawn,
    ProcWait,
    ProcTryWait,
    ProcKill,
    NumericToFloat,
    NumericF32ToF64,
    NumericF64ToF32,
    NumericF32ToBits,
    NumericF32FromBits,
    NumericF64ToBits,
    NumericF64FromBits,
    NumericTrunc,
    NumericParseIntRadix,
    NumericFormatIntRadix,
    MathFloor,
    MathCeil,
    MathRound,
    MathTrunc,
    MathSqrt,
    MathPow,
    MathExp,
    MathLn,
    MathSin,
    MathCos,
    MathTan,
    MathAtan2,
    MathAsin,
    MathAcos,
    MathAtan,
    MathLog2,
    MathLog10,
    MathHypot,
    MathSinh,
    MathCosh,
    MathTanh,
    MathFma,
    ArrayWithCapacity,
    ArraySplitMut,
    ArrayPush,
    ArrayPop,
    ArraySwap,
    ArrayReverse,
    ArraySort,
    MapWithCapacity,
    MapReplace,
    MapRemove,
    MapPopEntry,
    MapKeys,
    MapEntries,
    SetEmpty,
    SetWithCapacity,
    SetRawInsert,
    SetRawRemove,
    SetRawPopEntry,
    SetToArray,
    StringRepr,
    StringAt,
    StringEncodeUtf8,
    StringDecodeUtf8,
    StringStartsWith,
    StringEndsWith,
    StringContains,
    StringTrim,
    StringTrimStart,
    StringTrimEnd,
    StringSplit,
    StringReplace,
    StringJoin,
    StringRepeat,
    StringToAsciiLower,
    StringToAsciiUpper,
    StringScalars,
    StringFromScalars,
    BytesFromArray,
    BytesFromU8,
    BytesCopySlice,
    BytesFromSlice,
    BytesExtendSlice,
    BytesExtendStr,
    BytesConcatAll,
    BytesToHex,
    BytesFromHex,
    ReflectTupleLen,
    ReflectAttrs,
    ReflectOps,
    ReflectFns,
    ReflectDefaultValue,
    MetaEmbedStr,
    MetaEmbedBytes,
    ReflectTypeKind,
    ReflectIsWritable,
    ReflectIsComposite,
    ReflectIsLinear,
    ReflectIsFlat,
    ReflectSizeOf,
    ReflectAlignOf,
    ReflectOffsetOf,
    PlatformTargetOs,
    PlatformTargetArch,
    PlatformTargetName,
    FfiSameHandle,
    TimeNowMs,
    TimeNowNs,
    TimeUnixMs,
    TimeUnixNs,
    TimeLocalOffsetSec,
    TimeSleepMs,
    SysBufAlloc,
    SysBufSplitMut,
    SysBufFree,
    SysBufGet,
    SysBufSet,
    SysBufFill,
    SysBufCopyFrom,
    SysBufCopyWithin,
    SysBufEqual,
    SysBufResize,
    SysArenaNew,
    SysArenaUsed,
    SysArenaCap,
    SysArenaFree,
    SysArenaFixed,
    SysArenaFrame,
    SysArenaScoped,
    SysArenaInRegion,
    SysWriteBuf,
    SysReadBuf,
    SysFdOpen,
    SysFdClose,
    SysFdPoll,
    SysFdIoctl,
    SysClzU32,
    SysCtzU32,
    SysPopcountU32,
    SysClzU64,
    SysCtzU64,
    SysPopcountU64,
    SysWrappingAddU64,
    SysWrappingSubU64,
    SysWrappingMulU64,
    SysSaturatingAddU64,
    SysSaturatingSubU64,
    SysRotlU64,
    SysRotrU64,
    SysBswapU64,
    SysReverseBitsU64,
    SysExit,
    NetDnsResolve,
    NetTcpConnect,
    NetTcpAccept,
    NetTcpRead,
    NetTcpWrite,
    NetTcpClose,
    NetTcpListenerClose,
    NetTcpLocalAddr,
    NetUdpBind,
    NetUdpSendTo,
    NetUdpRecvFrom,
    NetUdpClose,
    NetUdpLocalAddr,
    MetaIsPortable,
    SyncFenceRaw,
    AtomicScoped,
    AtomicAlloc,
    AtomicFree,
    AtomicLoad,
    AtomicStore,
    AtomicSwap,
    AtomicFetchAdd,
    AtomicFetchSub,
    AtomicCas,
    AtomicFence,
    SysMmioRead,
    SysMmioWrite,
    AtomicStaticCell,
    StaticCriticalCell,
    StaticRingU8,
    StaticLock,
    StaticGet,
    StaticSet,
    StaticRingPush,
    StaticRingPop,
    StaticRingLen,
    ParJoin,
    ParAvailable,
    MutexCreate,
    MutexScoped,
    MutexLock,
    MutexTryLock,
    MutexGet,
    MutexSet,
    MutexFree,
    ChanBounded,
    ChanSend,
    ChanSendNew,
    ChanTrySend,
    ChanTrySendNew,
    ChanRecv,
    ChanRecvNew,
    ChanTryRecv,
    ChanCloseTx,
    ChanCloseRx,
    SharedCellCreate,
    SharedCellLoad,
    SharedCellStore,
    SharedCellCas,
    ConcScopeEnter,
    ConcScopeExit,
    ConcSpawn,
    ConcJoin,
    TaskJoin,
    ConcRace,
    ConcRaceAny,
    ConcWaitFd,
    ConcBlocking,
    ConcNotifyCreate,
    ConcNotifyEpoch,
    ConcNotifyNotifyAll,
    ConcNotifyWaitSince,
    ConcNotifyClose,
    ProcSpawnPiped,
    ProcExec,
    ProcSignalEnter,
    ProcSignalWait,
    ProcSignalExit,
    SysFdSetNonblocking,
    SysFdPollMany,
    SysFdSync,
    SysFdDatasync,
    SysFdIoctlBytes,
    SysFdSeek,
    SysFdReadAt,
    SysFdWriteAt,
    SysFdTruncate,
    SysFdSize,
    SysMmapFd,
    SysMunmap,
    SysMmapLen,
    SysMmapReadInto,
    SysMmapWriteFrom,
    SysRandomFill,
    EnvTempDir,
    EnvHomeDir,
    EnvExecutablePath,
    SysStrCopyBytes,
    SysFormatF64,
    SysFormatF32,
    FsReadLink,
    FsSymlink,
    FsSync,
    FsSetMode,
    FsSymlinkMetadata,
    FsFileOpen,
    FsFileReadChunk,
    FsFileReadAt,
    FsFileWriteChunk,
    FsFileWriteAt,
    FsFileSeek,
    FsFileSetLen,
    FsFileFlush,
    FsFileSync,
    FsFileMetadata,
    FsFileClose,
    NetTcpListenOpts,
    NetTcpSetOptions,
    NetTcpIntoFd,
    NetTcpReadBuf,
    NetTcpWriteSlice,
    NetTcpSplit,
    NetTcpReunite,
    NetTcpShutdown,
    NetTcpCloseReader,
    NetTcpCloseWriter,
    NetTcpStreamLocalAddr,
    NetTcpStreamPeerAddr,
    NetUnixConnect,
    NetUnixListen,
    NetUnixAccept,
    NetUnixRead,
    NetUnixWrite,
    NetUnixClose,
    NetUnixListenerClose,
    NetUnixIntoFd,
    ConcSimEnter,
    ConcSimExit,
    ConcHostEnter,
    ConcHostExit,
    ConcClockMs,
    ConcClockNs,
    ConcSleepMs,
    ConcYieldRaw,
    AioSubmitRead,
    AioSubmitWrite,
    AioWait,
    AioFinish,
    AioCancel,
    PlatformTargetIsLittleEndian,
    PlatformTargetPointerWidth,
    ArrayTruncate,
    StringIndexOfRaw,
    StringLastIndexOfRaw,
    FloatParseF64Raw,
    FloatParseF32Raw,
}

impl Intrinsic {
    /// Target host capability required to execute this runtime intrinsic.
    pub const fn target_capability(self) -> TargetCapability {
        use Intrinsic::*;
        match self {
            ReadStdinBytes | ReadStdinLine | ReadStdinExact => TargetCapability::Stdin,
            EnvArgs
            | EnvVar
            | EnvVars
            | EnvCurrentDir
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
            | FsReadLink
            | FsSymlink
            | FsSync
            | FsSetMode
            | FsSymlinkMetadata
            | FsFileOpen
            | FsFileReadChunk
            | FsFileReadAt
            | FsFileWriteChunk
            | FsFileWriteAt
            | FsFileSeek
            | FsFileSetLen
            | FsFileFlush
            | FsFileSync
            | FsFileMetadata
            | FsFileClose
            | ProcRun
            | ProcExit
            | ProcSpawn
            | ProcWait
            | ProcTryWait
            | ProcKill
            | ProcExec
            | ProcSignalEnter
            | ProcSignalWait
            | ProcSignalExit
            | NetDnsResolve
            | NetTcpConnect
            | NetTcpListenOpts
            | NetTcpSetOptions
            | NetTcpAccept
            | NetTcpRead
            | NetTcpWrite
            | NetTcpClose
            | NetTcpListenerClose
            | NetTcpLocalAddr
            | NetTcpReadBuf
            | NetTcpWriteSlice
            | NetTcpSplit
            | NetTcpReunite
            | NetTcpShutdown
            | NetTcpCloseReader
            | NetTcpCloseWriter
            | NetTcpStreamLocalAddr
            | NetTcpStreamPeerAddr
            | NetUdpBind
            | NetUdpSendTo
            | NetUdpRecvFrom
            | NetUdpClose
            | NetUdpLocalAddr
            | NetUnixConnect
            | NetUnixListen
            | NetUnixAccept
            | NetUnixRead
            | NetUnixWrite
            | NetUnixClose
            | NetUnixListenerClose => TargetCapability::OsHost,
            TimeSleepMs => TargetCapability::SyncSleep,
            SysBufFree | SysBufGet | SysBufSet | SysBufFill | SysBufCopyFrom | SysBufCopyWithin
            | SysBufEqual | SysBufResize | SysWriteBuf | SysReadBuf | SysFdOpen | SysFdClose
            | SysFdPoll | SysFdSetNonblocking | SysFdPollMany | SysFdIoctl | SysFdSync
            | SysFdDatasync | SysFdIoctlBytes | SysFdSeek | SysFdReadAt | SysFdWriteAt
            | SysFdTruncate | SysFdSize | SysMmapFd | SysMunmap | SysMmapLen | SysMmapReadInto
            | SysMmapWriteFrom | NetTcpIntoFd | NetUnixIntoFd | SysExit | ConcWaitFd
            | ProcSpawnPiped | SysMmioRead | SysMmioWrite | StaticCriticalCell | StaticRingU8
            | StaticLock | StaticGet | StaticSet | StaticRingPush | StaticRingPop
            | StaticRingLen | AioSubmitRead | AioSubmitWrite | AioWait | AioFinish | AioCancel => {
                TargetCapability::NativeSys
            }
            _ => TargetCapability::All,
        }
    }
    pub const fn is_structured_join(self) -> bool {
        matches!(self, Self::TaskJoin | Self::ParJoin)
    }

    /// Ordinary bodyless stdlib intrinsics whose `.ril` signatures in `std/*.ril`
    /// are typechecked directly via `declare_function()`.
    pub const fn uses_declared_signature(self) -> bool {
        use Intrinsic::*;
        !matches!(self, Len | Clone | ResumeCtl | UnwindCtl)
    }
}

/// Runtime representation selected by a structured join.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum JoinInput {
    Fields,
    Array,
    LinearArray,
}

impl JoinInput {
    pub const ALL: [Self; 3] = [Self::Fields, Self::Array, Self::LinearArray];
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum StdType {
    Option,
    Result,
    Set,
    Ctl,
    KeyOf,
    SumTagOf,
    Access,
    Slot,
    Field,
    AttrSpec,
    MetaNonPortable,
    MetaOwns,
    PlatformTargets,
    PanicReport,
    Len,
    Pre,
    IsTag,
    All,
    FfiHandle,
    FfiOwnedHandle,
    FfiError,
    FfiFault,
    FfiAsync,
    FfiSymbol,
    MetaMustHandle,
    MetaOpaque,
    MetaConsumeOnly,
    MetaStaticInit,
    SysBuffer,
    SysRegionToken,
    SysLayout,
    SysInterrupt,
    SysAtomicCell,
    SysStaticCriticalCell,
    SysStaticIrqRing,
    SyncMutexLock,
    SyncChanTx,
    SyncChanRx,
    SyncSharedCell,
    ConcScope,
    ConcTask,
    RingIoOp,
}

/// Metadata recorded for each bodyless foreign function declared inside a `use <target> ["mod"] as Name { ... }` block.
#[derive(Clone, Debug)]
pub struct DeclFnInfo {
    pub namespace: String,
    pub target: String,
    pub target_span: Span,
    pub module_override: Option<String>,
    pub decl_stmt: StmtId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DefinitionKind {
    Function,
    Constant,
    Type,
    Namespace(ScopeId),
    Effect(ScopeId),
    EffectAlias,
    Sum(ScopeId),
    Variant(DefinitionId),
    Local,
    Generic,
    Primitive(PrimitivePhase),
}

#[derive(Clone, Debug)]
pub struct Definition {
    pub name: Name,
    pub scope: ScopeId,
    pub visibility: Visibility,
    pub kind: DefinitionKind,
    pub stmt: Option<StmtId>,
}

#[derive(Clone, Debug)]
pub struct File {
    pub id: FileId,
    pub path: PathBuf,
    pub kind: FileKind,
    pub ast: Arc<Ast>,
    source: SourceFile,
    tokens: Arc<Vec<Token>>,
    trivia: Option<Arc<Vec<Trivia>>>,
    original: Option<Arc<File>>,
    expansion_budget: u64,
    expansion_failed: bool,
    probe_template_inputs: bool,
    pub(crate) template_constraints:
        Arc<BTreeMap<Span, lang_syntax::macro_syntax::TemplateConstraint>>,
    static_evaluator: Option<template_data::StaticEvaluator>,
    domain_planner: Option<domain::Planner>,
    layout_planners: Arc<BTreeMap<String, domain::LayoutPlanner>>,
    input_widths: Arc<domain::InputWidths>,
    layout_probes: Option<Vec<domain::ProbeInput>>,
    layout_plans: Option<Arc<expansion::domain::ReadyPlans>>,
    quote_checks: Arc<expansion::QuoteChecks>,
    input_handoffs: Arc<BTreeMap<Span, Vec<lang_syntax::syntax::ExprId>>>,
    origins: Arc<[expansion::origins::Origin]>,
    expansions: Arc<Vec<MacroExpansion>>,
    macro_scopes: Arc<expansion::imports::MacroScopes>,
}

impl File {
    pub fn new(source: SourceFile, kind: FileKind, ast: Ast, tokens: Vec<Token>) -> Self {
        Self {
            id: source.id(),
            path: source.path().into(),
            kind,
            ast: Arc::new(ast),
            source,
            tokens: Arc::new(tokens),
            trivia: None,
            original: None,
            expansion_budget: lang_source::DEFAULT_STATIC_BUDGET,
            expansion_failed: false,
            probe_template_inputs: false,
            template_constraints: Arc::default(),
            static_evaluator: None,
            domain_planner: None,
            layout_planners: Arc::default(),
            input_widths: Arc::default(),
            layout_probes: None,
            layout_plans: None,
            quote_checks: Arc::default(),
            input_handoffs: Arc::default(),
            origins: Arc::default(),
            expansions: Arc::default(),
            macro_scopes: Arc::default(),
        }
    }

    /// Syntax as supplied by the caller, before macro expansion.
    pub fn original(&self) -> &Self {
        self.original.as_deref().unwrap_or(self)
    }

    /// Admissible template positions at a resolved static constraint.
    pub fn set_template_constraint(
        &mut self,
        guard: Span,
        accepted: lang_syntax::macro_syntax::TemplateConstraint,
    ) {
        Arc::make_mut(&mut self.template_constraints).insert(guard, accepted);
    }

    pub fn set_expansion_budget(&mut self, budget: Option<u64>) {
        self.expansion_budget = budget.unwrap_or(lang_source::DEFAULT_STATIC_BUDGET);
    }

    pub fn with_trivia(mut self, trivia: Vec<Trivia>) -> Self {
        self.trivia = Some(Arc::new(trivia));
        self
    }

    pub fn token_text(&self, span: Span) -> impl Iterator<Item = &str> {
        let start = self
            .tokens
            .partition_point(|token| token.span.start < span.start);
        self.tokens
            .iter()
            .skip(start)
            .take_while(move |token| token.span.end <= span.end)
            .filter(|token| !matches!(token.kind, Kind::Newline | Kind::Eof))
            .map(|token| token.text(&self.source))
    }

    pub fn source(&self) -> &SourceFile {
        &self.source
    }

    pub fn source_text(&self) -> &str {
        self.source.text()
    }

    pub fn tokens(&self) -> &[Token] {
        &self.tokens
    }

    pub fn tokens_arc(&self) -> Arc<Vec<Token>> {
        Arc::clone(&self.tokens)
    }

    pub fn trivia_arc(&self) -> Option<Arc<Vec<Trivia>>> {
        self.trivia.as_ref().map(Arc::clone)
    }

    pub fn is_interface(&self) -> bool {
        self.kind == FileKind::Interface
    }
}

struct Scope {
    file: FileId,
    package: String,
    parent: Option<ScopeId>,
    cap: Visibility,
    names: BTreeMap<String, Entry>,
    primitive_module: Option<&'static str>,
    sub_stmt: Option<StmtId>,
}

#[derive(Clone, Copy, Eq, PartialEq)]
struct Entry {
    target: Target,
    visibility: Visibility,
    module_visibility: Visibility,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Target {
    Def(DefinitionId),
    Module(ScopeId),
    TypeAndModule(DefinitionId, ScopeId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Resolution {
    Definition(DefinitionId),
    Module(ScopeId),
    TypeAndModule(DefinitionId, ScopeId),
}

impl Resolution {
    pub const fn definition(self) -> Option<DefinitionId> {
        match self {
            Self::Definition(id) | Self::TypeAndModule(id, _) => Some(id),
            Self::Module(_) => None,
        }
    }

    pub const fn module(self) -> Option<ScopeId> {
        match self {
            Self::Module(id) | Self::TypeAndModule(_, id) => Some(id),
            Self::Definition(_) => None,
        }
    }
}

impl From<Target> for Resolution {
    fn from(target: Target) -> Self {
        match target {
            Target::Def(id) => Self::Definition(id),
            Target::Module(id) => Self::Module(id),
            Target::TypeAndModule(def, scope) => Self::TypeAndModule(def, scope),
        }
    }
}

/// A non-duplicate shadowing site recorded during HIR lowering for the
/// `shadowed_declaration` lint (outer non-local declaration, outer import,
/// module/`sub` declaration, or prelude binding).
#[derive(Clone, Debug)]
pub struct ShadowedDeclaration {
    pub span: Span,
    pub name: String,
    pub reason: &'static str,
}

pub struct Program {
    library: Library,
    files: BTreeMap<u32, File>,
    modules: BTreeMap<PathBuf, ScopeId>,
    roots: BTreeMap<u32, ScopeId>,
    scopes: Vec<Scope>,
    definitions: Vec<Definition>,
    defs_by_name_span: HashMap<Span, DefinitionId>,
    resolutions: HashMap<Span, Resolution>,
    resolutions_by_file: HashMap<FileId, Vec<(Span, DefinitionId)>>,
    namespace_owner: HashMap<ScopeId, DefinitionId>,
    effect_owner: HashMap<ScopeId, DefinitionId>,
    effect_by_label_map: HashMap<String, DefinitionId>,
    local_effects: BTreeSet<DefinitionId>,
    effect_params: BTreeMap<DefinitionId, bool>,
    package_edges: BTreeMap<String, Vec<(String, Span)>>,
    module_edges: BTreeMap<FileId, Vec<(FileId, Span)>>,
    std_types: BTreeMap<StdType, DefinitionId>,
    std_type_ids: HashMap<DefinitionId, StdType>,
    stdlib_files: BTreeSet<FileId>,
    embedded_stdlib_files: BTreeSet<FileId>,
    erased_indices: BTreeSet<DefinitionId>,
    signature_implicit_indices: HashMap<Span, Vec<DefinitionId>>,
    decl_fns: HashMap<DefinitionId, DeclFnInfo>,
    where_fn_siblings: HashMap<DefinitionId, Vec<DefinitionId>>,
    shadowed_declarations: Vec<ShadowedDeclaration>,
    pub target: CompileTarget,
    pub target_triple: Option<String>,
    pub entry: FileId,
    prelude: ScopeId,
    resource_ctx: ResourceContext,
    package_names: BTreeMap<String, String>,
    dep_mounts: BTreeMap<(String, String), String>,
}

impl Program {
    pub fn package_name(&self, mount: &str) -> Option<&str> {
        self.package_names.get(mount).map(String::as_str)
    }

    pub fn package_names(&self) -> &BTreeMap<String, String> {
        &self.package_names
    }

    pub fn module_key_for(&self, path: &Path) -> PathBuf {
        module_key_with_packages(path, &self.package_names)
    }

    pub fn shadowed_declarations(&self) -> &[ShadowedDeclaration] {
        &self.shadowed_declarations
    }

    pub fn def_by_name_span(&self, span: Span) -> Option<DefinitionId> {
        self.defs_by_name_span.get(&span).copied()
    }

    pub fn is_erased_index(&self, id: DefinitionId) -> bool {
        self.erased_indices.contains(&id)
    }

    pub fn is_sum_type_fn(&self, id: DefinitionId) -> bool {
        let def = self.definition(id);
        def.stmt.is_some_and(|stmt| {
            matches!(
                &self.file(def.name.span.file).ast.stmt(stmt).value.kind,
                StmtKind::Type(decl) if decl.is_sum_type_fn()
            )
        })
    }

    pub fn is_nominal_type_fn(&self, id: DefinitionId) -> bool {
        let def = self.definition(id);
        def.stmt.is_some_and(|stmt| {
            matches!(
                &self.file(def.name.span.file).ast.stmt(stmt).value.kind,
                StmtKind::Type(decl) if decl.is_nominal_type_fn()
            )
        })
    }

    /// Returns `true` when `id` is a `type fn -> type sum` or transparent type alias
    /// whose qualified `Name::Variant` lookup is deferred to `lang-ty`.
    pub fn may_produce_dynamic_sum(&self, id: DefinitionId) -> bool {
        let def = self.definition(id);
        def.stmt.is_some_and(|stmt| {
            matches!(
                &self.file(def.name.span.file).ast.stmt(stmt).value.kind,
                StmtKind::Type(decl)
                    if decl.is_sum_type_fn()
                        || (decl.kind == lang_syntax::syntax::TypeKind::Alias
                            && matches!(decl.definition, lang_syntax::syntax::TypeDefinition::Data(_)))
            )
        })
    }

    pub fn set_resource_context(&mut self, ctx: ResourceContext) {
        self.resource_ctx = ctx;
    }

    pub fn resource_context(&self) -> &ResourceContext {
        &self.resource_ctx
    }

    pub fn signature_implicit_indices(&self, arrow_span: Span) -> &[DefinitionId] {
        self.signature_implicit_indices
            .get(&arrow_span)
            .map_or(&[], Vec::as_slice)
    }

    pub fn resolutions(&self) -> impl Iterator<Item = (&Span, &Resolution)> {
        self.resolutions.iter()
    }
    pub fn is_stdlib_file(&self, file: FileId) -> bool {
        self.stdlib_files.contains(&file)
    }

    pub fn is_core_file(&self, file: FileId) -> bool {
        self.modules
            .get(Path::new("std/core"))
            .is_some_and(|&scope| self.scope(scope).file == file)
    }

    pub fn decl_info(&self, id: DefinitionId) -> Option<&DeclFnInfo> {
        self.decl_fns.get(&id)
    }

    pub fn where_fn_siblings(&self, id: DefinitionId) -> &[DefinitionId] {
        self.where_fn_siblings.get(&id).map_or(&[], Vec::as_slice)
    }

    pub fn is_decl_fn(&self, id: DefinitionId) -> bool {
        self.decl_fns.contains_key(&id)
    }

    pub fn decl_fn_ids(&self) -> impl Iterator<Item = (DefinitionId, &DeclFnInfo)> {
        self.decl_fns.iter().map(|(&id, info)| (id, info))
    }

    pub fn is_ffi_async_effect(&self, id: DefinitionId) -> bool {
        self.std_type(id) == Some(StdType::FfiAsync)
    }

    pub fn is_ffi_handle(&self, id: DefinitionId) -> bool {
        self.std_type(id) == Some(StdType::FfiHandle)
    }

    pub fn is_ffi_owned_handle(&self, id: DefinitionId) -> bool {
        self.std_type(id) == Some(StdType::FfiOwnedHandle)
    }

    pub fn is_module_level_fn(&self, id: DefinitionId) -> bool {
        let def = self.definition(id);
        if !matches!(
            def.kind,
            DefinitionKind::Function | DefinitionKind::Primitive(_)
        ) {
            return false;
        }
        self.scope(def.scope)
            .names
            .get(&def.name.value)
            .is_some_and(|entry| matches!(entry.target, Target::Def(found) if found == id))
    }

    pub fn is_ffi_error(&self, id: DefinitionId) -> bool {
        self.std_type(id) == Some(StdType::FfiError)
    }

    pub fn is_ffi_fault(&self, id: DefinitionId) -> bool {
        self.std_type(id) == Some(StdType::FfiFault)
    }

    pub fn is_sys_buffer(&self, id: DefinitionId) -> bool {
        self.std_type(id) == Some(StdType::SysBuffer)
    }

    pub fn is_sys_region_token(&self, id: DefinitionId) -> bool {
        self.std_type(id) == Some(StdType::SysRegionToken)
    }

    pub fn is_sys_atomic(&self, id: DefinitionId) -> bool {
        self.std_type(id) == Some(StdType::SysAtomicCell)
    }

    pub fn is_sys_static_handle(&self, id: DefinitionId) -> bool {
        matches!(
            self.std_type(id),
            Some(
                StdType::SysAtomicCell | StdType::SysStaticCriticalCell | StdType::SysStaticIrqRing
            )
        )
    }

    pub fn is_sync_mutex_lock(&self, id: DefinitionId) -> bool {
        self.std_type(id) == Some(StdType::SyncMutexLock)
    }

    pub fn is_sync_chan_tx(&self, id: DefinitionId) -> bool {
        self.std_type(id) == Some(StdType::SyncChanTx)
    }

    pub fn is_sync_chan_rx(&self, id: DefinitionId) -> bool {
        self.std_type(id) == Some(StdType::SyncChanRx)
    }

    pub fn is_embedded_stdlib_file(&self, file: FileId) -> bool {
        self.embedded_stdlib_files.contains(&file)
    }

    /// Returns `true` when all embedded standard-library modules were attached
    /// unmodified (none were shadowed by user-supplied `std/*` files).
    pub fn all_stdlib_embedded(&self) -> bool {
        self.embedded_stdlib_files.len() == builtins::stdlib_modules().len()
    }

    pub fn file_resolutions(&self, file: FileId) -> &[(Span, DefinitionId)] {
        self.resolutions_by_file
            .get(&file)
            .map_or(&[], Vec::as_slice)
    }

    /// Computes the transitive set of embedded stdlib definitions reachable
    /// from non-embedded files (user files and any on-disk `std/*` files being checked).
    pub fn reachable_stdlib_defs(&self) -> std::collections::HashSet<DefinitionId> {
        self.reachable_stdlib_from([])
    }

    /// A compiler client may invoke a static function by its resolved ID.
    /// Such a call has no expression in the importing module.
    pub fn reachable_stdlib_from(
        &self,
        roots: impl IntoIterator<Item = DefinitionId>,
    ) -> std::collections::HashSet<DefinitionId> {
        let mut reachable = std::collections::HashSet::new();
        let mut queue = std::collections::VecDeque::new();
        for root in roots {
            if reachable.insert(root) {
                queue.push_back(root);
            }
        }
        for file in self.files.values() {
            if self.is_embedded_stdlib_file(file.id) {
                continue;
            }
            for &(_, def_id) in self.file_resolutions(file.id) {
                let def = self.definition(def_id);
                if self.is_embedded_stdlib_file(def.name.span.file) && reachable.insert(def_id) {
                    queue.push_back(def_id);
                }
            }
        }
        while let Some(def_id) = queue.pop_front() {
            let def = self.definition(def_id);
            if self
                .intrinsic(def_id)
                .is_some_and(Intrinsic::is_structured_join)
            {
                for input in JoinInput::ALL {
                    if let Some(worker) = self.join_worker(def_id, input)
                        && reachable.insert(worker)
                    {
                        queue.push_back(worker);
                    }
                }
            }
            let Some(stmt) = def.stmt else {
                continue;
            };
            let node = self.file(def.name.span.file).ast.stmt(stmt);
            // Qualified paths resolve the selected member separately. The
            // namespace itself does not depend on all its sibling bodies.
            if matches!(node.value.kind, StmtKind::Sub { .. }) {
                continue;
            }
            for (_, target_id) in self.references_within(node.span) {
                let target = self.definition(target_id);
                if self.is_embedded_stdlib_file(target.name.span.file)
                    && reachable.insert(target_id)
                {
                    queue.push_back(target_id);
                }
            }
        }
        reachable
    }

    /// Select the private Ril implementation after the input shape is known.
    /// Resolve in the primitive's defining scope, independently of import names.
    pub fn join_worker(&self, id: DefinitionId, input: JoinInput) -> Option<DefinitionId> {
        let name = match (self.intrinsic(id)?, input) {
            (Intrinsic::TaskJoin, JoinInput::Array) => "collect_tasks",
            (Intrinsic::TaskJoin, JoinInput::LinearArray) => "consume_tasks",
            (Intrinsic::TaskJoin, JoinInput::Fields) => "collect_fields",
            (Intrinsic::ParJoin, JoinInput::Array) => "collect_jobs",
            (Intrinsic::ParJoin, JoinInput::LinearArray) => "consume_jobs",
            _ => return None,
        };
        let entry = self.scope(self.definition(id).scope).names.get(name)?;
        Resolution::from(entry.target).definition()
    }

    pub fn is_effect_param(&self, id: DefinitionId) -> bool {
        self.effect_params.contains_key(&id)
    }

    pub fn file(&self, id: FileId) -> &File {
        self.files
            .get(&id.0)
            .unwrap_or_else(|| lang_source::ice!("missing HIR file {}", id.0))
    }

    pub fn export_name(&self, id: DefinitionId) -> String {
        let def = self.definition(id);
        if let DefinitionKind::Variant(sum) = def.kind {
            return format!("{}::{}", self.export_name(sum), def.name.value);
        }
        if def.kind == DefinitionKind::Function
            && let Some(effect) = self.operation_effect(id)
        {
            return format!("{}::{}", self.export_name(effect), def.name.value);
        }
        let origin = self.scope(def.scope).file;
        let mut chain = vec![def.name.value.as_str()];
        let mut scope = def.scope;
        while let Some(parent) = self.declaration_parent(scope) {
            if let Some(&owner) = self.namespace_owner.get(&scope) {
                chain.push(self.definition(owner).name.value.as_str());
            }
            scope = parent;
        }
        chain.reverse();
        if let Some(file) = self.files.get(&origin.0) {
            format!("{}::{}", file.path.display(), chain.join("::"))
        } else {
            chain.join("::")
        }
    }

    pub fn primitive_module(&self, id: DefinitionId) -> Option<&'static str> {
        self.scope(self.definition(id).scope).primitive_module
    }

    pub fn unit_constructor(&self, id: DefinitionId) -> bool {
        let def = self.definition(id);
        if def.kind != DefinitionKind::Type {
            return false;
        }
        let Some(stmt) = def.stmt else {
            return false;
        };
        let file = self.file(def.name.span.file);
        matches!(
            &file.ast.stmt(stmt).value.kind,
            StmtKind::Type(declaration)
                if declaration.kind == lang_syntax::syntax::TypeKind::Nominal
                && matches!(declaration.definition, TypeDefinition::Unit)
        )
    }

    pub fn std_type(&self, id: DefinitionId) -> Option<StdType> {
        self.std_type_ids.get(&id).copied()
    }

    pub fn std_type_id(&self, kind: StdType) -> Option<DefinitionId> {
        self.std_types.get(&kind).copied()
    }

    pub fn is_ctl_type(&self, id: DefinitionId) -> bool {
        self.std_type(id) == Some(StdType::Ctl)
    }

    pub fn primitive_spec(&self, id: DefinitionId) -> Option<&'static PrimitiveSpec> {
        let def = self.definition(id);
        if !matches!(def.kind, DefinitionKind::Primitive(_)) {
            return None;
        }
        let module = self.primitive_module(id)?;
        builtins::lookup_primitive(module, def.name.value.as_str())
    }

    pub fn runtime_op(&self, id: DefinitionId) -> Option<lang_abi::ops::RuntimeOp> {
        self.primitive_spec(id)?.runtime_op
    }

    pub fn runtime_symbol(&self, id: DefinitionId) -> Option<&'static str> {
        self.runtime_op(id).map(lang_abi::ops::RuntimeOp::symbol)
    }

    pub fn intrinsic(&self, id: DefinitionId) -> Option<Intrinsic> {
        if let Some(spec) = self.primitive_spec(id) {
            return spec.intrinsic;
        }
        match self.std_type(id)? {
            StdType::Len => Some(Intrinsic::ProofLen),
            StdType::Pre => Some(Intrinsic::Pre),
            StdType::IsTag => Some(Intrinsic::IsTag),
            StdType::All => Some(Intrinsic::All),
            _ => None,
        }
    }
    pub fn operation_effect(&self, operation: DefinitionId) -> Option<DefinitionId> {
        let scope = self.definition(operation).scope;
        self.effect_owner.get(&scope).copied()
    }

    pub fn is_ctl_operation(&self, operation: DefinitionId) -> bool {
        let def = self.definition(operation);
        let Some(stmt) = def.stmt else {
            return false;
        };
        matches!(
            &self.file(def.name.span.file).ast.stmt(stmt).value.kind,
            StmtKind::Function(fun) if fun.signature.is_ctl
        )
    }

    /// Follows transparent non-generic `type Alias = Target` chains to reach the
    /// underlying syntactic type node.
    pub fn resolve_alias_ty(
        &self,
        mut file: FileId,
        mut ty: lang_syntax::syntax::TypeId,
    ) -> (FileId, lang_syntax::syntax::TypeId) {
        let mut visited = BTreeSet::new();
        loop {
            let lang_syntax::syntax::Type::Named(path) = &self.file(file).ast.ty(ty).value else {
                return (file, ty);
            };
            if path.segments.iter().any(|s| !s.arguments.is_empty()) {
                return (file, ty);
            }
            let Some(def_id) = self.resolve(path.span).and_then(Resolution::definition) else {
                return (file, ty);
            };
            if !visited.insert(def_id) {
                return (file, ty);
            }
            let def = self.definition(def_id);
            let Some(stmt) = def.stmt else {
                return (file, ty);
            };
            let def_file = def.name.span.file;
            let StmtKind::Type(decl) = &self.file(def_file).ast.stmt(stmt).value.kind else {
                return (file, ty);
            };
            if decl.kind != lang_syntax::syntax::TypeKind::Alias || !decl.generics.is_empty() {
                return (file, ty);
            }
            let lang_syntax::syntax::TypeDefinition::Data(target) = decl.definition else {
                return (file, ty);
            };
            file = def_file;
            ty = target;
        }
    }

    /// Returns `true` when `operation` is a `ctl` effect operation whose declared
    /// return type resolves (through transparent type aliases) to `never` (abort-only, never resumable).
    pub fn is_abort_only_ctl_operation(&self, operation: DefinitionId) -> bool {
        let def = self.definition(operation);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let def_file = def.name.span.file;
        let file = self.file(def_file);
        let StmtKind::Function(fun) = &file.ast.stmt(stmt).value.kind else {
            return false;
        };
        if !fun.signature.is_ctl {
            return false;
        }
        fun.signature.result.is_some_and(|res| {
            let (res_file, res_ty) = self.resolve_alias_ty(def_file, res);
            matches!(
                &self.file(res_file).ast.ty(res_ty).value,
                lang_syntax::syntax::Type::Named(path)
                    if matches!(path.segments.as_slice(), [seg] if seg.name.value == "never")
            )
        })
    }

    pub fn effect_rep_vis(&self, effect: DefinitionId) -> lang_syntax::syntax::RepVisibility {
        let def = self.definition(effect);
        let Some(stmt) = def.stmt else {
            return lang_syntax::syntax::RepVisibility::Transparent;
        };
        match &self.file(def.name.span.file).ast.stmt(stmt).value.kind {
            StmtKind::Effect { rep_vis, .. } => *rep_vis,
            _ => lang_syntax::syntax::RepVisibility::Transparent,
        }
    }

    pub fn is_effect_rep_accessible(&self, effect: DefinitionId, caller_scope: ScopeId) -> bool {
        let def = self.definition(effect);
        match self.effect_rep_vis(effect) {
            lang_syntax::syntax::RepVisibility::Transparent => true,
            lang_syntax::syntax::RepVisibility::Package => {
                self.same_package(def.scope, caller_scope)
            }
            lang_syntax::syntax::RepVisibility::Sub => {
                self.is_same_or_ancestor(def.scope, caller_scope)
            }
        }
    }

    pub fn effect_is_ctl_header(&self, effect: DefinitionId) -> bool {
        let def = self.definition(effect);
        let Some(stmt) = def.stmt else {
            return false;
        };
        matches!(
            &self.file(def.name.span.file).ast.stmt(stmt).value.kind,
            StmtKind::Effect { is_ctl: true, .. }
        )
    }

    pub fn effect_has_ctl(&self, effect: DefinitionId) -> bool {
        self.effect_is_ctl_header(effect)
            || self
                .effect_operations(effect)
                .any(|op| self.is_ctl_operation(op))
    }

    pub fn effect_has_fn(&self, effect: DefinitionId) -> bool {
        self.effect_operations(effect)
            .any(|op| !self.is_ctl_operation(op))
    }

    pub fn effect_label(&self, effect: DefinitionId) -> String {
        let export = self.export_name(effect);
        if self.local_effects.contains(&effect) {
            format!("{export}#{}", self.definition(effect).name.span.start)
        } else {
            export
        }
    }

    pub fn operation_label(&self, operation: DefinitionId) -> Option<String> {
        let effect = self.operation_effect(operation)?;
        Some(format!(
            "{}::{}",
            self.effect_label(effect),
            self.definition(operation).name.value
        ))
    }

    pub fn effect_operations(&self, effect: DefinitionId) -> impl Iterator<Item = DefinitionId> {
        let DefinitionKind::Effect(scope) = self.definition(effect).kind else {
            lang_source::ice!("operation lookup for a non-effect declaration");
        };
        self.scope(scope)
            .names
            .values()
            .filter_map(|entry| match entry.target {
                Target::Def(operation) | Target::TypeAndModule(operation, _) => Some(operation),
                Target::Module(_) => None,
            })
    }

    pub fn effect_includes(&self, covering: DefinitionId, actual: DefinitionId) -> bool {
        covering == actual
    }

    pub fn effect_by_label(&self, label: &str) -> Option<DefinitionId> {
        if let Some(&id) = self.effect_by_label_map.get(label) {
            return Some(id);
        }
        self.definitions().find_map(|(id, def)| {
            (matches!(def.kind, DefinitionKind::Effect(_)) && self.effect_label(id) == label)
                .then_some(id)
        })
    }

    pub fn effect_covers(&self, covering: &str, actual: &str) -> bool {
        covering == actual
    }

    pub fn included_effects(&self, effect: DefinitionId) -> impl Iterator<Item = DefinitionId> {
        std::iter::once(effect)
    }

    pub fn same_package(&self, a: ScopeId, b: ScopeId) -> bool {
        self.scope(a).package == self.scope(b).package
    }

    pub fn module_scope(&self, id: FileId) -> ScopeId {
        self.roots
            .get(&id.0)
            .copied()
            .unwrap_or_else(|| lang_source::ice!("missing module scope {}", id.0))
    }

    pub fn prelude_scope(&self) -> ScopeId {
        self.prelude
    }

    pub fn scope_parent(&self, scope: ScopeId) -> Option<ScopeId> {
        self.scope(scope).parent
    }

    pub fn scope_file(&self, scope: ScopeId) -> FileId {
        self.scope(scope).file
    }

    pub fn scope_entries(&self, scope: ScopeId) -> Vec<(String, Resolution, Visibility)> {
        self.scope(scope)
            .names
            .iter()
            .flat_map(|(name, entry)| {
                entry
                    .components()
                    .map(move |(item, visibility)| (name.clone(), item, visibility))
            })
            .collect()
    }

    pub fn visible_prelude_entries(&self, caller: ScopeId) -> Vec<(String, Resolution)> {
        let scope = self.prelude;
        let only_builtins = self.is_core_file(self.scope(caller).file);
        self.scope(scope)
            .names
            .iter()
            .filter_map(|(name, entry)| {
                let entry = self.view(scope, caller, *entry)?;
                if only_builtins {
                    let is_builtin_prim = matches!(
                        entry.target,
                        Target::Def(id) if self.definition(id).name.span.file == FileId::BUILTIN
                    );
                    if !is_builtin_prim {
                        return None;
                    }
                }
                let target = match entry.target {
                    Target::Module(target) if self.is_same_or_ancestor(target, caller) => {
                        return None;
                    }
                    Target::TypeAndModule(def, target)
                        if self.is_same_or_ancestor(target, caller) =>
                    {
                        Target::Def(def)
                    }
                    other => other,
                };
                Some((name.clone(), Resolution::from(target)))
            })
            .collect()
    }

    pub fn module_scopes(&self) -> impl Iterator<Item = (&PathBuf, ScopeId)> {
        self.modules.iter().map(|(k, &v)| (k, v))
    }

    pub fn is_visible(&self, owner: ScopeId, viewer: ScopeId, visibility: Visibility) -> bool {
        self.visible(owner, viewer, visibility)
    }

    pub fn files(&self) -> impl Iterator<Item = &File> {
        self.files.values()
    }

    pub fn definition(&self, id: DefinitionId) -> &Definition {
        self.definitions
            .get(id.0)
            .unwrap_or_else(|| lang_source::ice!("missing HIR definition {:?}", id))
    }

    pub fn definitions(&self) -> impl Iterator<Item = (DefinitionId, &Definition)> {
        self.definitions
            .iter()
            .enumerate()
            .map(|(index, def)| (DefinitionId(index), def))
    }

    pub fn resolve(&self, span: Span) -> Option<Resolution> {
        self.resolutions.get(&span).copied()
    }

    pub fn references_within(
        &self,
        outer: Span,
    ) -> impl Iterator<Item = (Span, DefinitionId)> + '_ {
        self.resolutions_by_file
            .get(&outer.file)
            .into_iter()
            .flat_map(move |entries| {
                let start = entries.partition_point(|(span, _)| span.start < outer.start);
                entries
                    .get(start..)
                    .unwrap_or(&[])
                    .iter()
                    .copied()
                    .take_while(move |(span, _)| span.start <= outer.end)
            })
            .filter(move |(span, _)| span.end <= outer.end)
    }

    pub fn bindings_within(&self, outer: Span) -> BTreeSet<DefinitionId> {
        self.references_within(outer)
            .filter_map(|(span, id)| {
                let def = self.definition(id);
                (def.kind == DefinitionKind::Local && def.name.span == span).then_some(id)
            })
            .collect()
    }

    pub fn ast_for(&self, defining: DefinitionId) -> &Ast {
        &self.file(self.definition(defining).name.span.file).ast
    }

    pub fn primitive_module_of(&self, id: DefinitionId) -> Option<&'static str> {
        let def = self.definition(id);
        self.scope(def.scope).primitive_module
    }

    fn scope(&self, id: ScopeId) -> &Scope {
        self.scopes
            .get(id.0)
            .unwrap_or_else(|| lang_source::ice!("missing HIR scope {:?}", id))
    }

    fn scope_mut(&mut self, id: ScopeId) -> &mut Scope {
        self.scopes
            .get_mut(id.0)
            .unwrap_or_else(|| lang_source::ice!("missing HIR scope {:?}", id))
    }

    fn new_scope(
        &mut self,
        file: FileId,
        package: String,
        parent: Option<ScopeId>,
        cap: Visibility,
    ) -> ScopeId {
        let id = ScopeId(self.scopes.len());
        self.scopes.push(Scope {
            file,
            package,
            parent,
            cap,
            names: BTreeMap::new(),
            primitive_module: None,
            sub_stmt: None,
        });
        id
    }

    pub fn parent_scope(&self, id: ScopeId) -> Option<ScopeId> {
        self.scope(id).parent
    }

    /// An FFI namespace has no lexical Super link. Its owner still forms
    /// part of every member's export name and supplies inherited contracts.
    fn declaration_parent(&self, scope: ScopeId) -> Option<ScopeId> {
        self.scope(scope).parent.or_else(|| {
            self.namespace_owner
                .get(&scope)
                .map(|&owner| self.definition(owner).scope)
        })
    }

    /// Returns `(sub_inner_scope, file, sub_stmt)` for every enclosing `sub` of `scope`,
    /// ordered from outermost to innermost.
    pub fn enclosing_sub_stmts(&self, scope: ScopeId) -> Vec<(ScopeId, FileId, StmtId)> {
        let mut chain = Vec::new();
        let mut cur = Some(scope);
        while let Some(s) = cur {
            let sc = self.scope(s);
            if let Some(stmt_id) = sc.sub_stmt {
                chain.push((s, sc.file, stmt_id));
            }
            cur = self.declaration_parent(s);
        }
        chain.reverse();
        chain
    }

    fn child(&mut self, scope: ScopeId, visibility: Visibility, isolated: bool) -> ScopeId {
        let parent = self.scope(scope);
        let cap = parent.cap.min(visibility);
        self.new_scope(
            parent.file,
            parent.package.clone(),
            isolated.then_some(scope),
            cap,
        )
    }

    fn new_def(
        &mut self,
        scope: ScopeId,
        name: Name,
        kind: DefinitionKind,
        stmt: Option<StmtId>,
        visibility: Visibility,
    ) -> DefinitionId {
        self.new_def_inner(scope, name, kind, stmt, visibility, true)
    }

    fn new_def_inner(
        &mut self,
        scope: ScopeId,
        name: Name,
        kind: DefinitionKind,
        stmt: Option<StmtId>,
        visibility: Visibility,
        record_resolution: bool,
    ) -> DefinitionId {
        let id = DefinitionId(self.definitions.len());
        if record_resolution
            && name.value != "_"
            && (stmt.is_some() || !matches!(kind, DefinitionKind::Primitive(_)))
        {
            self.resolutions
                .insert(name.span, Resolution::Definition(id));
        }
        match kind {
            DefinitionKind::Namespace(child_scope) => {
                self.namespace_owner.insert(child_scope, id);
            }
            DefinitionKind::Effect(child_scope) => {
                self.effect_owner.insert(child_scope, id);
            }
            _ => {}
        }
        if name.span.file != FileId::BUILTIN {
            self.defs_by_name_span.entry(name.span).or_insert(id);
        }
        self.definitions.push(Definition {
            name,
            scope,
            kind,
            stmt,
            visibility: visibility.min(self.scope(scope).cap),
        });
        id
    }

    fn is_module_type(&self, def: DefinitionId) -> bool {
        matches!(
            self.definition(def).kind,
            DefinitionKind::Type | DefinitionKind::Primitive(_) | DefinitionKind::Sum(_)
        )
    }

    fn register(
        &mut self,
        scope: ScopeId,
        name: Name,
        kind: DefinitionKind,
        stmt: StmtId,
        visibility: Visibility,
    ) -> Result<DefinitionId, Diagnostic> {
        let def = self.new_def(
            scope,
            name.clone(),
            kind,
            Some(stmt),
            visibility.min(self.scope(scope).cap),
        );
        self.insert(scope, &name, Entry::new(Target::Def(def), visibility))?;
        Ok(def)
    }

    /// Peels any outer `Type::Refined(Some(inner), _)` wrappers to reach the underlying base AST type.
    pub fn peel_refined_ty(
        ast: &lang_syntax::syntax::Ast,
        mut ty_id: lang_syntax::syntax::TypeId,
    ) -> lang_syntax::syntax::TypeId {
        while let lang_syntax::syntax::Type::Refined(Some(inner), _) = ast.ty(ty_id).value {
            ty_id = inner;
        }
        ty_id
    }

    /// Reports whether `ty_id` is a range, inline refinement, or homogeneous value literal/range union
    /// alias usable as a static refinement predicate (e.g. `Nat`, `Byte`, `UnicodeScalar`, `Method`).
    pub fn is_refinement_alias_ty(&self, file: FileId, ty_id: lang_syntax::syntax::TypeId) -> bool {
        let ast = &self.file(file).ast;
        match &ast.ty(ty_id).value {
            lang_syntax::syntax::Type::Range { .. } | lang_syntax::syntax::Type::Refined(..) => {
                true
            }
            lang_syntax::syntax::Type::TypeSet(members) => {
                !members.is_empty()
                    && members.iter().all(|&m| {
                        matches!(
                            ast.ty(m).value,
                            lang_syntax::syntax::Type::Literal(_)
                                | lang_syntax::syntax::Type::Range { .. }
                        )
                    })
            }
            _ => false,
        }
    }

    pub fn resolve_static_proof_guard(
        &self,
        path: &lang_syntax::syntax::Path,
    ) -> Option<DefinitionId> {
        let id = self.resolve(path.span).and_then(|res| res.definition())?;
        let def = self.definition(id);
        if def.kind == DefinitionKind::Type
            && let Some(stmt) = def.stmt
            && let StmtKind::Type(decl) = &self.file(def.name.span.file).ast.stmt(stmt).value.kind
            && (matches!(
                decl.definition,
                lang_syntax::syntax::TypeDefinition::Function(_, _, _)
                    | lang_syntax::syntax::TypeDefinition::BuiltinFunction(_, _)
            ) || matches!(
                decl.definition,
                lang_syntax::syntax::TypeDefinition::Data(ty_id)
                    if decl.kind == lang_syntax::syntax::TypeKind::Alias
                        && self.is_refinement_alias_ty(def.name.span.file, ty_id)
            ))
        {
            Some(id)
        } else {
            None
        }
    }

    pub fn ty_has_static_refinement(
        ast: &lang_syntax::syntax::Ast,
        ty: lang_syntax::syntax::TypeId,
    ) -> bool {
        use lang_syntax::syntax::Type;
        match &ast.ty(ty).value {
            Type::Refined(..) | Type::Range { .. } | Type::SizedArray { .. } | Type::Literal(_) => {
                true
            }
            Type::TypeSet(members) => {
                !members.is_empty()
                    && members
                        .iter()
                        .all(|&m| matches!(ast.ty(m).value, Type::Literal(_) | Type::Range { .. }))
            }
            Type::Option(inner) | Type::Array(_, inner) | Type::Raw(inner) => {
                Self::ty_has_static_refinement(ast, *inner)
            }
            Type::Result(ok, err) | Type::Map(ok, _, err) => {
                Self::ty_has_static_refinement(ast, *ok)
                    || Self::ty_has_static_refinement(ast, *err)
            }
            Type::Tuple(items) => items
                .iter()
                .any(|&(_, item)| Self::ty_has_static_refinement(ast, item)),
            Type::Record { fields, .. } => fields
                .iter()
                .any(|f| Self::ty_has_static_refinement(ast, f.ty)),
            _ => false,
        }
    }

    pub fn has_static_param_proof(&self, def_id: DefinitionId) -> bool {
        let def = self.definition(def_id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let file = def.name.span.file;
        let ast = &self.file(file).ast;
        let StmtKind::Function(fun) = &ast.stmt(stmt).value.kind else {
            return false;
        };
        fun.signature.params.iter().any(|p| {
            !p.is_meta
                && p.ty
                    .is_some_and(|ty| Self::ty_has_static_refinement(ast, ty))
        }) || fun.signature.where_proofs.iter().any(|wp| match &wp.kind {
            lang_syntax::syntax::WhereProofKind::Entry(pred) => match pred {
                lang_syntax::syntax::RefinementPred::Named(p) => {
                    self.resolve_static_proof_guard(p).is_some()
                }
                lang_syntax::syntax::RefinementPred::Expr(_)
                | lang_syntax::syntax::RefinementPred::Lambda { .. }
                | lang_syntax::syntax::RefinementPred::Range { .. }
                | lang_syntax::syntax::RefinementPred::In { .. } => true,
            },
            lang_syntax::syntax::WhereProofKind::Exit(_)
            | lang_syntax::syntax::WhereProofKind::Recur(_) => false,
        })
    }

    pub fn is_with_fn(&self, id: DefinitionId) -> bool {
        let def = self.definition(id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        matches!(
            &self.file(def.name.span.file).ast.stmt(stmt).value.kind,
            StmtKind::Function(fun) if fun.is_with
        )
    }

    fn namespace(&self, target: Target) -> Option<ScopeId> {
        match target {
            Target::Module(scope) | Target::TypeAndModule(_, scope) => Some(scope),
            Target::Def(def) => match self.definition(def).kind {
                DefinitionKind::Namespace(scope)
                | DefinitionKind::Effect(scope)
                | DefinitionKind::Sum(scope) => Some(scope),
                _ => None,
            },
        }
    }

    pub fn is_same_or_ancestor(&self, ancestor: ScopeId, mut scope: ScopeId) -> bool {
        loop {
            if scope == ancestor {
                return true;
            }
            let Some(parent) = self.scope(scope).parent else {
                return false;
            };
            scope = parent;
        }
    }

    fn record_package_edge(&mut self, from: ScopeId, to: ScopeId, span: Span) {
        let from_pkg = self.scope(from).package.clone();
        let to_pkg = self.scope(to).package.clone();
        if from_pkg != to_pkg {
            self.package_edges
                .entry(from_pkg)
                .or_default()
                .push((to_pkg, span));
        }
        let from_file = self.scope(from).file;
        let to_file = self.scope(to).file;
        if from_file != to_file && from_file != FileId::BUILTIN && to_file != FileId::BUILTIN {
            self.module_edges
                .entry(from_file)
                .or_default()
                .push((to_file, span));
        }
    }

    pub(crate) fn is_prelude_public_name(&self, name: &str) -> bool {
        self.scope(self.prelude)
            .names
            .get(name)
            .is_some_and(|e| e.visibility == Visibility::Public)
    }

    fn visible(&self, owner: ScopeId, viewer: ScopeId, visibility: Visibility) -> bool {
        self.is_same_or_ancestor(owner, viewer)
            || visibility == Visibility::Public
            || visibility == Visibility::Package
                && self.scope(owner).package == self.scope(viewer).package
    }

    fn lookup_prelude(&self, caller: ScopeId, name: &Name) -> Result<Target, Diagnostic> {
        let scope = self.prelude;
        let caller_file = self.scope(caller).file;
        let stdlib_only_builtins = self.is_core_file(caller_file);
        if let Some(entry) = self.scope(scope).names.get(&name.value) {
            if stdlib_only_builtins {
                let is_builtin_prim = matches!(
                    entry.target,
                    Target::Def(id) if self.definition(id).name.span.file == FileId::BUILTIN
                );
                if !is_builtin_prim {
                    return Err(Diagnostic::error(
                        Code::E0204,
                        name.span,
                        format!("cannot resolve {}", name.value),
                    ));
                }
            }
            let entry = self.view(scope, caller, *entry).ok_or_else(|| {
                Diagnostic::error(
                    Code::E0201,
                    name.span,
                    format!("{} is private to its module", name.value),
                )
            })?;
            let target = match entry.target {
                Target::Module(target) if self.is_same_or_ancestor(target, caller) => {
                    return Err(Diagnostic::error(
                        Code::E0204,
                        name.span,
                        format!("cannot resolve {}", name.value),
                    ));
                }
                Target::TypeAndModule(def, target) if self.is_same_or_ancestor(target, caller) => {
                    Target::Def(def)
                }
                other => other,
            };
            return Ok(target);
        }
        Err(Diagnostic::error(
            Code::E0204,
            name.span,
            format!("cannot resolve {}", name.value),
        ))
    }

    fn lookup(
        &self,
        caller: ScopeId,
        scope: ScopeId,
        name: &Name,
        missing: Code,
    ) -> Result<Target, Diagnostic> {
        if let Some(entry) = self.scope(scope).names.get(&name.value) {
            return self
                .view(scope, caller, *entry)
                .map(|e| e.target)
                .ok_or_else(|| {
                    Diagnostic::error(
                        Code::E0201,
                        name.span,
                        format!("{} is private to its module", name.value),
                    )
                });
        }
        Err(Diagnostic::error(
            missing,
            name.span,
            format!("cannot resolve {}", name.value),
        ))
    }

    /// Returns `true` if `file` is the embedded or overlaid `std/test.ril` module.
    pub fn is_testing_stdlib_file(&self, file: FileId) -> bool {
        self.is_stdlib_file(file)
            && self.file(file).path.file_name().and_then(|n| n.to_str()) == Some("test.ril")
    }

    /// Returns `true` if `stmt` carries a `meta(...)` attribute resolving to `Test::Case`.
    pub fn stmt_has_test_attr(&self, file: FileId, stmt: &lang_syntax::syntax::Stmt) -> bool {
        let ast = &self.file(file).ast;
        stmt.attrs.iter().any(|&attr_id| {
            let expr = ast.expr(attr_id);
            let lang_syntax::syntax::Expr::Path(path) = &expr.value else {
                return false;
            };
            let Some(Resolution::Definition(def_id)) = self.resolve(path.span) else {
                return false;
            };
            let def = self.definition(def_id);
            def.name.value == "Case" && self.is_testing_stdlib_file(def.name.span.file)
        })
    }
}

/// Returns `true` if `path` names a dedicated test module (`*_test.ril` or inside a `tests/` dir).
pub fn is_test_module_path(path: &std::path::Path) -> bool {
    let is_suffix_test = path
        .file_stem()
        .and_then(|s| s.to_str())
        .is_some_and(|s| s.ends_with("_test"));
    let in_tests_dir = path
        .components()
        .any(|c| matches!(c, std::path::Component::Normal(s) if s == "tests"));
    is_suffix_test || in_tests_dir
}
