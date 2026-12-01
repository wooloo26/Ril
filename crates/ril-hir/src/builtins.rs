use std::{path::Path, sync::OnceLock};

use ril_source::{
    diag::{Code, Diagnostic},
    span::{FileId, SourceFile, Span},
};

use ril_syntax::{
    lexer,
    parser::{self, FileKind},
    syntax::{Function, GenericParam, StmtKind, TypeDecl},
};

use super::{File, Intrinsic, PrimitivePhase, StdType};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PrimitiveSpec {
    pub module: &'static str,
    pub name: &'static str,
    pub phase: PrimitivePhase,
    pub runtime_symbol: Option<&'static str>,
    pub intrinsic: Option<Intrinsic>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PrimitiveTypeSpec {
    pub module: &'static str,
    pub name: &'static str,
    pub std_type: StdType,
    pub primitive_phase: Option<PrimitivePhase>,
}

const fn prim(
    module: &'static str,
    name: &'static str,
    phase: PrimitivePhase,
    runtime_symbol: Option<&'static str>,
    intrinsic: Option<Intrinsic>,
) -> PrimitiveSpec {
    PrimitiveSpec {
        module,
        name,
        phase,
        runtime_symbol,
        intrinsic,
    }
}

const fn ptype(
    module: &'static str,
    name: &'static str,
    std_type: StdType,
    primitive_phase: Option<PrimitivePhase>,
) -> PrimitiveTypeSpec {
    PrimitiveTypeSpec {
        module,
        name,
        std_type,
        primitive_phase,
    }
}

/// Single central manifest of compiler-known standard library types.
pub const PRIMITIVE_TYPES: &[PrimitiveTypeSpec] = {
    use PrimitivePhase::Runtime;
    use StdType::*;
    &[
        ptype("Core", "Option", Option, None),
        ptype("Core", "Result", Result, None),
        ptype("Panic", "Report", PanicReport, None),
        ptype("Panic", "Error", PanicError, None),
        ptype("Core", "Derived", Derived, Some(Runtime)),
        ptype("Meta", "KeyOf", KeyOf, None),
        ptype("Meta", "Access", Access, None),
        ptype("Meta", "Slot", Slot, None),
        ptype("Meta", "Field", Field, None),
        ptype("Core", "Set", Set, None),
    ]
};

/// Single central manifest of all bodyless standard library primitives.
///
/// Ordinary bodied `.ril` functions in `std/*.ril` are NOT listed here and can
/// be added, edited, or moved without touching compiler code.
pub const PRIMITIVE_FNS: &[PrimitiveSpec] = {
    use Intrinsic::*;
    use PrimitivePhase::{Both, Proof, Runtime, Static};
    &[
        // Core & Prelude
        prim("Core", "len", Both, Some("ril_rt_len"), Some(Len)),
        prim("Prelude", "clone", Both, Some("ril_rt_clone"), Some(Clone)),
        prim("Prelude", "derive", Both, None, Some(Derive)),
        prim(
            "Core",
            "unwind_ctl",
            Runtime,
            Some("ril_rt_abort_ctl"),
            Some(UnwindCtl),
        ),
        prim("Panic", "recover", Runtime, None, Some(RecoverPanic)),
        prim(
            "Core",
            "compile_error_code",
            Static,
            None,
            Some(CompileErrorCode),
        ),
        prim(
            "Platform",
            "target_os",
            Static,
            None,
            Some(PlatformTargetOs),
        ),
        prim(
            "Platform",
            "target_arch",
            Static,
            None,
            Some(PlatformTargetArch),
        ),
        // Proof
        prim("Proof", "len", Proof, None, Some(ProofLen)),
        prim("Proof", "has", Proof, None, Some(HasKey)),
        prim("Proof", "pre", Proof, None, Some(Pre)),
        prim("Proof", "is_non_nan", Proof, None, Some(FloatIsNonNaN)),
        prim("Proof", "is_finite", Proof, None, Some(FloatIsFinite)),
        prim("Proof", "all_in_bounds", Proof, None, Some(AllInBounds)),
        prim("Core", "panic", Both, Some("ril_rt_panic"), Some(Panic)),
        // Io / File / Env / Fs / Process
        prim("Io", "print", Runtime, Some("ril_rt_print"), Some(Print)),
        prim("Io", "eprint", Runtime, Some("ril_rt_eprint"), Some(Eprint)),
        prim(
            "Io",
            "read_stdin_bytes",
            Runtime,
            Some("ril_rt_read_stdin_bytes"),
            Some(ReadStdinBytes),
        ),
        prim(
            "File",
            "read",
            Runtime,
            Some("ril_rt_file_read"),
            Some(FileRead),
        ),
        prim(
            "File",
            "write",
            Runtime,
            Some("ril_rt_file_write"),
            Some(FileWrite),
        ),
        prim(
            "Env",
            "args",
            Runtime,
            Some("ril_rt_env_args"),
            Some(EnvArgs),
        ),
        prim("Env", "get", Runtime, Some("ril_rt_env_var"), Some(EnvVar)),
        prim(
            "Env",
            "vars",
            Runtime,
            Some("ril_rt_env_vars"),
            Some(EnvVars),
        ),
        prim(
            "Env",
            "current_dir",
            Runtime,
            Some("ril_rt_env_current_dir"),
            Some(EnvCurrentDir),
        ),
        prim(
            "Fs",
            "read_bytes",
            Runtime,
            Some("ril_rt_fs_read_bytes"),
            Some(FsReadBytes),
        ),
        prim(
            "Fs",
            "write_bytes",
            Runtime,
            Some("ril_rt_fs_write_bytes"),
            Some(FsWriteBytes),
        ),
        prim(
            "Fs",
            "read_dir_raw",
            Runtime,
            Some("ril_rt_fs_read_dir"),
            Some(FsReadDir),
        ),
        prim(
            "Fs",
            "metadata_raw",
            Runtime,
            Some("ril_rt_fs_metadata"),
            Some(FsMetadata),
        ),
        prim(
            "Fs",
            "canonicalize",
            Runtime,
            Some("ril_rt_fs_canonicalize"),
            Some(FsCanonicalize),
        ),
        prim(
            "Fs",
            "create_dir_all",
            Runtime,
            Some("ril_rt_fs_create_dir_all"),
            Some(FsCreateDirAll),
        ),
        prim(
            "Fs",
            "remove_file",
            Runtime,
            Some("ril_rt_fs_remove_file"),
            Some(FsRemoveFile),
        ),
        prim(
            "Fs",
            "remove_dir_all",
            Runtime,
            Some("ril_rt_fs_remove_dir_all"),
            Some(FsRemoveDirAll),
        ),
        prim(
            "Fs",
            "rename",
            Runtime,
            Some("ril_rt_fs_rename"),
            Some(FsRename),
        ),
        prim(
            "Fs",
            "make_temp_dir",
            Runtime,
            Some("ril_rt_fs_make_temp_dir"),
            Some(FsMakeTempDir),
        ),
        prim(
            "Process",
            "run_raw",
            Runtime,
            Some("ril_rt_proc_run"),
            Some(ProcRun),
        ),
        prim(
            "Process",
            "exit",
            Runtime,
            Some("ril_rt_proc_exit"),
            Some(ProcExit),
        ),
        prim(
            "Process",
            "spawn_raw",
            Runtime,
            Some("ril_rt_proc_spawn"),
            Some(ProcSpawn),
        ),
        prim(
            "Process",
            "wait_raw",
            Runtime,
            Some("ril_rt_proc_wait"),
            Some(ProcWait),
        ),
        prim(
            "Process",
            "try_wait_raw",
            Runtime,
            Some("ril_rt_proc_try_wait"),
            Some(ProcTryWait),
        ),
        prim(
            "Process",
            "kill_raw",
            Runtime,
            Some("ril_rt_proc_kill"),
            Some(ProcKill),
        ),
        // Time
        prim(
            "Time",
            "now_ms",
            Runtime,
            Some("ril_rt_time_now_ms"),
            Some(TimeNowMs),
        ),
        prim(
            "Time",
            "now_ns",
            Runtime,
            Some("ril_rt_time_now_ns"),
            Some(TimeNowNs),
        ),
        prim(
            "Time",
            "sleep_ms",
            Runtime,
            Some("ril_rt_time_sleep_ms"),
            Some(TimeSleepMs),
        ),
        // Numeric
        prim(
            "Numeric",
            "to_f64",
            Both,
            Some("ril_rt_to_f64"),
            Some(NumericToF64),
        ),
        prim(
            "Numeric",
            "to_int_trunc",
            Both,
            Some("ril_rt_trunc"),
            Some(NumericTrunc),
        ),
        prim(
            "Numeric",
            "parse_f64",
            Both,
            Some("ril_rt_parse_f64"),
            Some(NumericParseF64),
        ),
        // Math
        prim(
            "Math",
            "floor",
            Both,
            Some("ril_rt_math_floor"),
            Some(MathFloor),
        ),
        prim(
            "Math",
            "ceil",
            Both,
            Some("ril_rt_math_ceil"),
            Some(MathCeil),
        ),
        prim(
            "Math",
            "round",
            Both,
            Some("ril_rt_math_round"),
            Some(MathRound),
        ),
        prim(
            "Math",
            "trunc",
            Both,
            Some("ril_rt_math_trunc"),
            Some(MathTrunc),
        ),
        prim(
            "Math",
            "sqrt",
            Both,
            Some("ril_rt_math_sqrt"),
            Some(MathSqrt),
        ),
        prim("Math", "pow", Both, Some("ril_rt_math_pow"), Some(MathPow)),
        prim("Math", "exp", Both, Some("ril_rt_math_exp"), Some(MathExp)),
        prim("Math", "ln", Both, Some("ril_rt_math_ln"), Some(MathLn)),
        prim("Math", "sin", Both, Some("ril_rt_math_sin"), Some(MathSin)),
        prim("Math", "cos", Both, Some("ril_rt_math_cos"), Some(MathCos)),
        prim("Math", "tan", Both, Some("ril_rt_math_tan"), Some(MathTan)),
        prim(
            "Math",
            "atan2",
            Both,
            Some("ril_rt_math_atan2"),
            Some(MathAtan2),
        ),
        // Array
        prim(
            "Array",
            "push",
            Both,
            Some("ril_rt_append"),
            Some(ArrayPush),
        ),
        prim(
            "Array",
            "pop",
            Both,
            Some("ril_rt_array_pop"),
            Some(ArrayPop),
        ),
        prim(
            "Array",
            "swap",
            Both,
            Some("ril_rt_array_swap"),
            Some(ArraySwap),
        ),
        prim(
            "Array",
            "insert",
            Both,
            Some("ril_rt_array_insert"),
            Some(ArrayInsert),
        ),
        prim(
            "Array",
            "remove",
            Both,
            Some("ril_rt_array_remove"),
            Some(ArrayRemove),
        ),
        // Map
        prim(
            "Map",
            "replace",
            Both,
            Some("ril_rt_map_replace"),
            Some(MapReplace),
        ),
        prim(
            "Map",
            "remove",
            Both,
            Some("ril_rt_map_remove"),
            Some(MapRemove),
        ),
        prim(
            "Map",
            "pop_entry",
            Both,
            Some("ril_rt_map_pop_entry"),
            Some(MapPopEntry),
        ),
        prim(
            "Map",
            "contains",
            Both,
            Some("ril_rt_map_contains"),
            Some(MapContains),
        ),
        prim("Map", "keys", Both, Some("ril_rt_map_keys"), Some(MapKeys)),
        // String
        prim("String", "repr", Both, None, Some(StringRepr)),
        prim(
            "String",
            "concat_many",
            Both,
            Some("ril_rt_concat_many"),
            Some(StringConcatMany),
        ),
        prim(
            "String",
            "scalar_at",
            Both,
            Some("ril_rt_str_at"),
            Some(StringAt),
        ),
        prim(
            "String",
            "scalars",
            Both,
            Some("ril_rt_str_scalars"),
            Some(StringScalars),
        ),
        prim(
            "String",
            "from_scalars",
            Both,
            Some("ril_rt_str_from_scalars"),
            Some(StringFromScalars),
        ),
        prim(
            "String",
            "encode_utf8",
            Both,
            Some("ril_rt_encode_utf8"),
            Some(StringEncodeUtf8),
        ),
        prim(
            "String",
            "decode_utf8",
            Both,
            Some("ril_rt_decode_utf8"),
            Some(StringDecodeUtf8),
        ),
        // Bytes
        prim(
            "Bytes",
            "from_array",
            Both,
            Some("ril_rt_bytes_from_array"),
            Some(BytesFromArray),
        ),
        // Meta
        prim("Meta", "type_name", Static, None, Some(TypeName)),
        prim("Meta", "field_keys", Static, None, Some(ReflectFieldKeys)),
        prim("Meta", "fields", Static, None, Some(Fields)),
        prim("Meta", "tuple_len", Static, None, Some(ReflectTupleLen)),
        prim("Meta", "sum_tags", Static, None, Some(SumTags)),
        prim("Meta", "is_opaque", Static, None, Some(ReflectIsOpaque)),
        prim(
            "Meta",
            "is_opaque_shared_object",
            Static,
            None,
            Some(ReflectIsOpaqueSharedObject),
        ),
        prim("Meta", "is_linear", Static, None, Some(ReflectIsLinear)),
        prim("Meta", "type_attrs", Static, None, Some(ReflectTypeAttrs)),
        prim("Meta", "field_attrs", Static, None, Some(ReflectFieldAttrs)),
        prim("Meta", "sum_attrs", Static, None, Some(ReflectSumAttrs)),
        prim(
            "Meta",
            "default_value",
            Static,
            None,
            Some(ReflectDefaultValue),
        ),
    ]
};

pub(crate) fn lookup_primitive(module_name: &str, name: &str) -> Option<&'static PrimitiveSpec> {
    PRIMITIVE_FNS
        .iter()
        .find(|spec| spec.module == module_name && spec.name == name)
}

pub(super) enum TypeRegistration {
    Primitive(PrimitivePhase),
    Regular,
}

pub(super) struct StdModule {
    pub(super) module_name: &'static str,
    pub(super) import_key: &'static str,
    pub(super) file: File,
}

const STD_SOURCES: &[(&str, &str, &str, &str)] = &[
    (
        "Core",
        "ril/core",
        "ril/std/core.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/core.ril")),
    ),
    (
        "Meta",
        "ril/meta",
        "ril/std/meta.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/meta.ril")),
    ),
    (
        "Proof",
        "ril/proof",
        "ril/std/proof.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/proof.ril")),
    ),
    (
        "Prelude",
        "ril/prelude",
        "ril/std/prelude.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/prelude.ril"
        )),
    ),
    (
        "Numeric",
        "ril/numeric",
        "ril/std/numeric.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/numeric.ril"
        )),
    ),
    (
        "Array",
        "ril/array",
        "ril/std/array.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/array.ril")),
    ),
    (
        "Map",
        "ril/map",
        "ril/std/map.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/map.ril")),
    ),
    (
        "Set",
        "ril/set",
        "ril/std/set.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/set.ril")),
    ),
    (
        "String",
        "ril/string",
        "ril/std/string.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/string.ril")),
    ),
    (
        "Bytes",
        "ril/bytes",
        "ril/std/bytes.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/bytes.ril")),
    ),
    (
        "Io",
        "ril/io",
        "ril/std/io.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/io.ril")),
    ),
    (
        "File",
        "ril/file",
        "ril/std/file.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/file.ril")),
    ),
    (
        "Math",
        "ril/math",
        "ril/std/math.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/math.ril")),
    ),
    (
        "Options",
        "ril/options",
        "ril/std/options.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/options.ril"
        )),
    ),
    (
        "Results",
        "ril/results",
        "ril/std/results.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/results.ril"
        )),
    ),
    (
        "Panic",
        "ril/panic",
        "ril/std/panic.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/panic.ril")),
    ),
    (
        "Time",
        "ril/time",
        "ril/std/time.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/time.ril")),
    ),
    (
        "Platform",
        "ril/platform",
        "ril/std/platform.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/platform.ril"
        )),
    ),
    (
        "Env",
        "ril/env",
        "ril/std/env.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/env.ril")),
    ),
    (
        "Path",
        "ril/path",
        "ril/std/path.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/path.ril")),
    ),
    (
        "Fs",
        "ril/fs",
        "ril/std/fs.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/fs.ril")),
    ),
    (
        "Process",
        "ril/process",
        "ril/std/process.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/process.ril"
        )),
    ),
    (
        "Fmt",
        "ril/fmt",
        "ril/std/fmt.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/fmt.ril")),
    ),
    (
        "Cli",
        "ril/cli",
        "ril/std/cli.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/cli.ril")),
    ),
    (
        "Diff",
        "ril/diff",
        "ril/std/diff.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/diff.ril")),
    ),
    (
        "Json",
        "ril/json",
        "ril/std/json.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/json.ril")),
    ),
    (
        "Toml",
        "ril/toml",
        "ril/std/toml.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/toml.ril")),
    ),
    (
        "Regex",
        "ril/regex",
        "ril/std/regex.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/regex.ril")),
    ),
    (
        "Testing",
        "ril/testing",
        "ril/std/testing.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/testing.ril"
        )),
    ),
];

fn render_diagnostic(source: &SourceFile, diag: &Diagnostic) -> String {
    let mut map = ril_source::span::SourceMap::default();
    let _ = map.add_with_id(source.id(), source.path().into(), source.text().as_bytes());
    let mut out = Vec::new();
    let _ = diag.render(&map, &mut out);
    String::from_utf8_lossy(&out).into_owned()
}

fn parse_embedded(path_str: &str, text: &str) -> File {
    let path = Path::new(path_str);
    let id = FileId::from_path(path);
    let source = SourceFile::from_bytes(id, path.into(), text.as_bytes())
        .unwrap_or_else(|error| ril_source::ice!("invalid stdlib source {path_str}: {error}"));
    let tokens = lexer::lex(&source).unwrap_or_else(|error| {
        ril_source::ice!(
            "invalid stdlib tokens in {path_str}:\n{}",
            render_diagnostic(&source, &error)
        )
    });
    let ast = parser::parse(&source, &tokens, FileKind::Module).unwrap_or_else(|error| {
        ril_source::ice!(
            "invalid stdlib AST in {path_str}:\n{}",
            render_diagnostic(&source, &error)
        )
    });
    File::new(source, FileKind::Module, ast, tokens)
}

pub(super) fn stdlib_modules() -> &'static [StdModule] {
    static MODULES: OnceLock<Vec<StdModule>> = OnceLock::new();
    MODULES.get_or_init(|| {
        STD_SOURCES
            .iter()
            .map(|&(module_name, import_key, path_str, text)| StdModule {
                module_name,
                import_key,
                file: parse_embedded(path_str, text),
            })
            .collect()
    })
}

/// Returns `(stem, module_name)` pairs for all built-in standard library modules
/// (e.g., `("prelude", "Prelude")`, `("array", "Array")`).
pub fn stdlib_module_specs() -> impl Iterator<Item = (&'static str, &'static str)> {
    STD_SOURCES
        .iter()
        .filter_map(|&(module_name, import_key, _, _)| {
            Some((import_key.strip_prefix("ril/")?, module_name))
        })
}

pub(super) fn module(path: &Path) -> Option<&'static str> {
    let raw = path.to_str()?;
    let stem = raw
        .strip_prefix("ril/std/")
        .or_else(|| raw.strip_prefix("ril/"))?
        .strip_suffix(".ril")?;
    STD_SOURCES
        .iter()
        .find(|&&(_, import_key, _, _)| import_key.strip_prefix("ril/") == Some(stem))
        .map(|&(module_name, _, _, _)| module_name)
}

pub(super) fn std_import_key(path: &Path) -> Option<&'static str> {
    let raw = path.to_str()?;
    let stem = raw.strip_prefix("ril/std/")?.strip_suffix(".ril")?;
    STD_SOURCES
        .iter()
        .find(|&&(_, import_key, _, _)| import_key.strip_prefix("ril/") == Some(stem))
        .map(|&(_, import_key, _, _)| import_key)
}

pub(super) fn std_type_for(module_name: &str, name: &str) -> Option<StdType> {
    PRIMITIVE_TYPES
        .iter()
        .find(|spec| spec.module == module_name && spec.name == name)
        .map(|spec| spec.std_type)
}

fn is_embedded_std(path: &Path) -> bool {
    path.to_str().is_some_and(|s| s.starts_with("ril/std/"))
}

fn registered_module_file(module_name: &str) -> Option<&'static File> {
    stdlib_modules()
        .iter()
        .find(|m| m.module_name == module_name)
        .map(|m| &m.file)
}

fn signature(
    file: &File,
    start: Span,
    declaration: Span,
    parameters: &[GenericParam],
) -> Vec<String> {
    let mut tokens = Vec::new();
    let mut input = file.token_text(start.join(declaration)).peekable();
    while let Some(token) = input.next() {
        if token == ","
            && input
                .peek()
                .is_some_and(|next| matches!(*next, ")" | ">" | "}"))
        {
            continue;
        }
        if token == ">>" {
            tokens.extend([">".into(), ">".into()]);
        } else if let Some(index) = parameters
            .iter()
            .position(|param| param.name.value == token)
        {
            tokens.push(format!("#{index}"));
        } else {
            tokens.push(token.into());
        }
    }
    tokens
}

pub(super) fn registered_type(
    file: &File,
    declaration: Span,
    actual: &TypeDecl,
) -> Option<Result<TypeRegistration, Diagnostic>> {
    let module_name = module(&file.path)?;
    let primitive_phase = PRIMITIVE_TYPES
        .iter()
        .find(|spec| spec.module == module_name && spec.name == actual.name.value)
        .and_then(|spec| spec.primitive_phase);
    let registration = match primitive_phase {
        Some(phase) => TypeRegistration::Primitive(phase),
        None => TypeRegistration::Regular,
    };
    if is_embedded_std(&file.path) {
        return Some(Ok(registration));
    }
    let registered = registered_module_file(module_name)?;
    let (node, expected) = registered.ast.items.iter().find_map(|&item| {
        let node = registered.ast.stmt(item);
        match &node.value.kind {
            StmtKind::Type(ty) if actual.name.value == ty.name.value => Some((node, ty)),
            _ => None,
        }
    })?;
    if actual.kind != expected.kind
        || actual.is_linear != expected.is_linear
        || signature(file, actual.name.span, declaration, &actual.generics)
            != signature(
                registered,
                expected.name.span,
                node.span,
                &expected.generics,
            )
    {
        return Some(Err(mismatch(actual.name.span)));
    }
    Some(Ok(registration))
}

pub(super) fn bodyless(
    file: &File,
    declaration: Span,
    function: &Function,
) -> Result<PrimitivePhase, Diagnostic> {
    let Some(module_name) = module(&file.path) else {
        return Err(missing_body(function.name.span));
    };
    let name = function.name.value.as_str();
    let Some(spec) = lookup_primitive(module_name, name) else {
        return Err(missing_body(function.name.span));
    };
    if is_embedded_std(&file.path) {
        return Ok(spec.phase);
    }
    let Some(registered) = registered_module_file(module_name) else {
        return Err(missing_body(function.name.span));
    };
    let Some((node, expected)) = registered.ast.items.iter().find_map(|&item| {
        let node = registered.ast.stmt(item);
        match &node.value.kind {
            StmtKind::Function(expected) if expected.name.value == name => Some((node, expected)),
            _ => None,
        }
    }) else {
        return Err(missing_body(function.name.span));
    };
    if function.is_meta == expected.is_meta
        && function.is_proof == expected.is_proof
        && signature(file, function.name.span, declaration, &function.generics)
            == signature(
                registered,
                expected.name.span,
                node.span,
                &expected.generics,
            )
    {
        Ok(spec.phase)
    } else {
        Err(mismatch(function.name.span))
    }
}

pub(super) fn missing_body(span: Span) -> Diagnostic {
    Diagnostic::error(Code::E0902, span, "function requires a body")
}

fn mismatch(span: Span) -> Diagnostic {
    Diagnostic::error(
        Code::E0909,
        span,
        "declaration differs from the registered primitive signature",
    )
}
