use std::{path::Path, sync::OnceLock};

use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, SourceFile, Span},
};

use lang_syntax::{
    lexer,
    parser::{self, FileKind},
    syntax::{Function, GenericParam, StmtId, StmtKind, TypeDecl},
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
        ptype("Meta", "AttrSpec", AttrSpec, None),
        ptype("Core", "Set", Set, None),
        ptype("Core", "Len", Len, None),
        ptype("Core", "Pre", Pre, None),
        ptype("Core", "KeyIn", KeyIn, None),
        ptype("Core", "IsTag", IsTag, None),
        ptype("Core", "All", All, None),
        ptype("Core", "Rank", Rank, None),
    ]
};

/// Single central manifest of all bodyless standard library primitives.
///
/// Ordinary bodied `.ril` functions in `std/*.ril` are NOT listed here and can
/// be added, edited, or moved without touching compiler code.
pub const PRIMITIVE_FNS: &[PrimitiveSpec] = {
    use Intrinsic::*;
    use PrimitivePhase::{Both, Runtime, Static};
    &[
        // Core & Prelude
        prim("Core", "len", Both, Some("lrt_len"), Some(Len)),
        prim("Prelude", "clone", Both, Some("lrt_clone"), Some(Clone)),
        prim("Prelude", "derive", Both, None, Some(Derive)),
        prim(
            "Core::Ctl",
            "unwind",
            Runtime,
            Some("lrt_abort_ctl"),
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
        prim("Core", "panic", Both, Some("lrt_panic"), Some(Panic)),
        // Io / Env / Fs / Process
        prim("Io", "print_raw", Runtime, Some("lrt_print"), Some(Print)),
        prim(
            "Io",
            "eprint_raw",
            Runtime,
            Some("lrt_eprint"),
            Some(Eprint),
        ),
        prim(
            "Io",
            "read_stdin_bytes_raw",
            Runtime,
            Some("lrt_read_stdin_bytes"),
            Some(ReadStdinBytes),
        ),
        prim(
            "Env",
            "args_raw",
            Runtime,
            Some("lrt_env_args"),
            Some(EnvArgs),
        ),
        prim("Env", "get_raw", Runtime, Some("lrt_env_var"), Some(EnvVar)),
        prim(
            "Env",
            "vars_raw",
            Runtime,
            Some("lrt_env_vars"),
            Some(EnvVars),
        ),
        prim(
            "Env",
            "current_dir_raw",
            Runtime,
            Some("lrt_env_current_dir"),
            Some(EnvCurrentDir),
        ),
        prim(
            "Fs",
            "read_bytes_raw",
            Runtime,
            Some("lrt_fs_read_bytes"),
            Some(FsReadBytes),
        ),
        prim(
            "Fs",
            "write_bytes_raw",
            Runtime,
            Some("lrt_fs_write_bytes"),
            Some(FsWriteBytes),
        ),
        prim(
            "Fs",
            "read_dir_raw",
            Runtime,
            Some("lrt_fs_read_dir"),
            Some(FsReadDir),
        ),
        prim(
            "Fs",
            "metadata_raw",
            Runtime,
            Some("lrt_fs_metadata"),
            Some(FsMetadata),
        ),
        prim(
            "Fs",
            "canonicalize_raw",
            Runtime,
            Some("lrt_fs_canonicalize"),
            Some(FsCanonicalize),
        ),
        prim(
            "Fs",
            "create_dir_all_raw",
            Runtime,
            Some("lrt_fs_create_dir_all"),
            Some(FsCreateDirAll),
        ),
        prim(
            "Fs",
            "remove_file_raw",
            Runtime,
            Some("lrt_fs_remove_file"),
            Some(FsRemoveFile),
        ),
        prim(
            "Fs",
            "remove_dir_all_raw",
            Runtime,
            Some("lrt_fs_remove_dir_all"),
            Some(FsRemoveDirAll),
        ),
        prim(
            "Fs",
            "rename_raw",
            Runtime,
            Some("lrt_fs_rename"),
            Some(FsRename),
        ),
        prim(
            "Fs",
            "make_temp_dir",
            Runtime,
            Some("lrt_fs_make_temp_dir"),
            Some(FsMakeTempDir),
        ),
        prim(
            "Process",
            "run_raw",
            Runtime,
            Some("lrt_proc_run"),
            Some(ProcRun),
        ),
        prim(
            "Process",
            "exit",
            Runtime,
            Some("lrt_proc_exit"),
            Some(ProcExit),
        ),
        prim(
            "Process",
            "spawn_raw",
            Runtime,
            Some("lrt_proc_spawn"),
            Some(ProcSpawn),
        ),
        prim(
            "Process",
            "wait_raw",
            Runtime,
            Some("lrt_proc_wait"),
            Some(ProcWait),
        ),
        prim(
            "Process",
            "try_wait_raw",
            Runtime,
            Some("lrt_proc_try_wait"),
            Some(ProcTryWait),
        ),
        prim(
            "Process",
            "kill_raw",
            Runtime,
            Some("lrt_proc_kill"),
            Some(ProcKill),
        ),
        // Time
        prim(
            "Time",
            "now_ms_raw",
            Runtime,
            Some("lrt_time_now_ms"),
            Some(TimeNowMs),
        ),
        prim(
            "Time",
            "now_ns_raw",
            Runtime,
            Some("lrt_time_now_ns"),
            Some(TimeNowNs),
        ),
        prim(
            "Time",
            "sleep_ms_raw",
            Runtime,
            Some("lrt_time_sleep_ms"),
            Some(TimeSleepMs),
        ),
        // Numeric
        prim(
            "Numeric",
            "to_f64",
            Both,
            Some("lrt_to_f64"),
            Some(NumericToF64),
        ),
        prim(
            "Numeric",
            "to_int_trunc",
            Both,
            Some("lrt_trunc"),
            Some(NumericTrunc),
        ),
        prim(
            "Numeric",
            "parse_f64",
            Both,
            Some("lrt_parse_f64"),
            Some(NumericParseF64),
        ),
        // Math
        prim(
            "Math",
            "floor",
            Both,
            Some("lrt_math_floor"),
            Some(MathFloor),
        ),
        prim("Math", "ceil", Both, Some("lrt_math_ceil"), Some(MathCeil)),
        prim(
            "Math",
            "round",
            Both,
            Some("lrt_math_round"),
            Some(MathRound),
        ),
        prim(
            "Math",
            "trunc",
            Both,
            Some("lrt_math_trunc"),
            Some(MathTrunc),
        ),
        prim("Math", "sqrt", Both, Some("lrt_math_sqrt"), Some(MathSqrt)),
        prim("Math", "pow", Both, Some("lrt_math_pow"), Some(MathPow)),
        prim("Math", "exp", Both, Some("lrt_math_exp"), Some(MathExp)),
        prim("Math", "ln", Both, Some("lrt_math_ln"), Some(MathLn)),
        prim("Math", "sin", Both, Some("lrt_math_sin"), Some(MathSin)),
        prim("Math", "cos", Both, Some("lrt_math_cos"), Some(MathCos)),
        prim("Math", "tan", Both, Some("lrt_math_tan"), Some(MathTan)),
        prim(
            "Math",
            "atan2",
            Both,
            Some("lrt_math_atan2"),
            Some(MathAtan2),
        ),
        // Array
        prim("Array", "push", Both, Some("lrt_append"), Some(ArrayPush)),
        prim("Array", "pop", Both, Some("lrt_array_pop"), Some(ArrayPop)),
        prim(
            "Array",
            "swap",
            Both,
            Some("lrt_array_swap"),
            Some(ArraySwap),
        ),
        prim(
            "Array",
            "remove",
            Both,
            Some("lrt_array_remove"),
            Some(ArrayRemove),
        ),
        // Map
        prim(
            "Map",
            "replace",
            Both,
            Some("lrt_map_replace"),
            Some(MapReplace),
        ),
        prim(
            "Map",
            "remove",
            Both,
            Some("lrt_map_remove"),
            Some(MapRemove),
        ),
        prim(
            "Map",
            "pop_entry",
            Both,
            Some("lrt_map_pop_entry"),
            Some(MapPopEntry),
        ),
        prim("Map", "keys", Both, Some("lrt_map_keys"), Some(MapKeys)),
        prim(
            "Map",
            "entries",
            Both,
            Some("lrt_map_entries"),
            Some(MapEntries),
        ),
        // String
        prim("String", "repr", Both, None, Some(StringRepr)),
        prim(
            "String",
            "concat_all",
            Both,
            Some("lrt_concat_many"),
            Some(StringConcatMany),
        ),
        prim(
            "String",
            "scalar_at",
            Both,
            Some("lrt_str_at"),
            Some(StringAt),
        ),
        prim(
            "String",
            "scalars",
            Both,
            Some("lrt_str_scalars"),
            Some(StringScalars),
        ),
        prim(
            "String",
            "from_scalars",
            Both,
            Some("lrt_str_from_scalars"),
            Some(StringFromScalars),
        ),
        prim(
            "String",
            "encode_utf8",
            Both,
            Some("lrt_encode_utf8"),
            Some(StringEncodeUtf8),
        ),
        prim(
            "String",
            "decode_utf8",
            Both,
            Some("lrt_decode_utf8"),
            Some(StringDecodeUtf8),
        ),
        // Bytes
        prim(
            "Bytes",
            "from_array",
            Both,
            Some("lrt_bytes_from_array"),
            Some(BytesFromArray),
        ),
        // Meta
        prim("Meta", "type_name", Static, None, Some(TypeName)),
        prim("Meta", "fields", Static, None, Some(Fields)),
        prim("Meta", "tuple_len", Static, None, Some(ReflectTupleLen)),
        prim("Meta", "sum_tags", Static, None, Some(SumTags)),
        prim("Meta", "sum_cases", Static, None, Some(SumCases)),
        prim("Meta", "dispatch", Both, None, Some(MetaDispatch)),
        prim("Meta", "type_kind", Static, None, Some(ReflectTypeKind)),
        prim(
            "Meta",
            "is_shared_object",
            Static,
            None,
            Some(ReflectIsSharedObject),
        ),
        prim("Meta", "is_linear", Static, None, Some(ReflectIsLinear)),
        prim("Meta", "type_attrs", Static, None, Some(ReflectTypeAttrs)),
        prim("Meta", "field_attrs", Static, None, Some(ReflectFieldAttrs)),
        prim("Meta", "sum_attrs", Static, None, Some(ReflectSumAttrs)),
        prim("Meta", "fn_attrs", Static, None, Some(ReflectFnAttrs)),
        prim("Meta", "eff_ops", Static, None, Some(ReflectEffOps)),
        prim(
            "Meta",
            "eff_op_attrs",
            Static,
            None,
            Some(ReflectEffOpAttrs),
        ),
        prim(
            "Meta",
            "sub_fn_names",
            Static,
            None,
            Some(ReflectSubFnNames),
        ),
        prim(
            "Meta",
            "sub_fn_attrs",
            Static,
            None,
            Some(ReflectSubFnAttrs),
        ),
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
        "std/core",
        "std/core.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/core.ril")),
    ),
    (
        "Meta",
        "std/meta",
        "std/meta.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/meta.ril")),
    ),
    (
        "Prelude",
        "std/prelude",
        "std/prelude.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/prelude.ril"
        )),
    ),
    (
        "Numeric",
        "std/numeric",
        "std/numeric.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/numeric.ril"
        )),
    ),
    (
        "Array",
        "std/array",
        "std/array.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/array.ril")),
    ),
    (
        "Map",
        "std/map",
        "std/map.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/map.ril")),
    ),
    (
        "Set",
        "std/set",
        "std/set.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/set.ril")),
    ),
    (
        "String",
        "std/string",
        "std/string.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/string.ril")),
    ),
    (
        "Bytes",
        "std/bytes",
        "std/bytes.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/bytes.ril")),
    ),
    (
        "Io",
        "std/io",
        "std/io.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/io.ril")),
    ),
    (
        "Math",
        "std/math",
        "std/math.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/math.ril")),
    ),
    (
        "Options",
        "std/options",
        "std/options.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/options.ril"
        )),
    ),
    (
        "Results",
        "std/results",
        "std/results.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/results.ril"
        )),
    ),
    (
        "Panic",
        "std/panic",
        "std/panic.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/panic.ril")),
    ),
    (
        "Time",
        "std/time",
        "std/time.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/time.ril")),
    ),
    (
        "Platform",
        "std/platform",
        "std/platform.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/platform.ril"
        )),
    ),
    (
        "Env",
        "std/env",
        "std/env.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/env.ril")),
    ),
    (
        "Path",
        "std/path",
        "std/path.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/path.ril")),
    ),
    (
        "Fs",
        "std/fs",
        "std/fs.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/fs.ril")),
    ),
    (
        "Process",
        "std/process",
        "std/process.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/process.ril"
        )),
    ),
    (
        "Os",
        "std/os",
        "std/os.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/os.ril")),
    ),
    (
        "Fmt",
        "std/fmt",
        "std/fmt.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/fmt.ril")),
    ),
    (
        "Cli",
        "std/cli",
        "std/cli.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/cli.ril")),
    ),
    (
        "Diff",
        "std/diff",
        "std/diff.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/diff.ril")),
    ),
    (
        "Json",
        "std/json",
        "std/json.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/json.ril")),
    ),
    (
        "Toml",
        "std/toml",
        "std/toml.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/toml.ril")),
    ),
    (
        "Regex",
        "std/regex",
        "std/regex.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/regex.ril")),
    ),
    (
        "Testing",
        "std/testing",
        "std/testing.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/testing.ril"
        )),
    ),
];

fn render_diagnostic(source: &SourceFile, diag: &Diagnostic) -> String {
    let mut map = lang_source::span::SourceMap::default();
    let _ = map.add_with_id(source.id(), source.path().into(), source.text().as_bytes());
    let mut out = Vec::new();
    let _ = diag.render(&map, &mut out);
    String::from_utf8_lossy(&out).into_owned()
}

fn parse_embedded(path_str: &str, text: &str) -> File {
    let path = Path::new(path_str);
    let id = FileId::from_path(path);
    let source = SourceFile::from_bytes(id, path.into(), text.as_bytes())
        .unwrap_or_else(|error| lang_source::ice!("invalid stdlib source {path_str}: {error}"));
    let tokens = lexer::lex(&source).unwrap_or_else(|error| {
        lang_source::ice!(
            "invalid stdlib tokens in {path_str}:\n{}",
            render_diagnostic(&source, &error)
        )
    });
    let ast = parser::parse(&source, &tokens, FileKind::Module).unwrap_or_else(|error| {
        lang_source::ice!(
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
            Some((import_key.strip_prefix("std/")?, module_name))
        })
}

pub(super) fn module(path: &Path) -> Option<&'static str> {
    let raw = path.to_str()?;
    let stem = raw.strip_prefix("std/")?.strip_suffix(".ril")?;
    STD_SOURCES
        .iter()
        .find(|&&(_, import_key, _, _)| import_key.strip_prefix("std/") == Some(stem))
        .map(|&(module_name, _, _, _)| module_name)
}

pub(super) fn std_import_key(path: &Path) -> Option<&'static str> {
    let raw = path.to_str()?;
    let stem = raw.strip_prefix("std/")?.strip_suffix(".ril")?;
    STD_SOURCES
        .iter()
        .find(|&&(_, import_key, _, _)| import_key.strip_prefix("std/") == Some(stem))
        .map(|&(_, import_key, _, _)| import_key)
}

pub(super) fn std_type_for(module_name: &str, name: &str) -> Option<StdType> {
    PRIMITIVE_TYPES
        .iter()
        .find(|spec| spec.module == module_name && spec.name == name)
        .map(|spec| spec.std_type)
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
        if let Some(index) = parameters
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
    is_embedded: bool,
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
    if is_embedded {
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
        || actual.rep_vis != expected.rep_vis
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

pub(super) fn sub_module(parent: &'static str, sub: &str) -> Option<&'static str> {
    match (parent, sub) {
        ("Core", "Ctl") => Some("Core::Ctl"),
        _ => None,
    }
}

pub(super) fn bodyless(
    file: &File,
    is_embedded: bool,
    module_name: &'static str,
    declaration: Span,
    function: &Function,
) -> Result<PrimitivePhase, Diagnostic> {
    let name = function.name.value.as_str();
    let Some(spec) = lookup_primitive(module_name, name) else {
        return Err(missing_body(function.name.span));
    };
    if is_embedded {
        return Ok(spec.phase);
    }
    let (root_module, sub_name) = match module_name.split_once("::") {
        Some((root, sub)) => (root, Some(sub)),
        None => (module_name, None),
    };
    let Some(registered) = registered_module_file(root_module) else {
        return Err(missing_body(function.name.span));
    };
    let items: &[StmtId] = if let Some(sub) = sub_name {
        let Some(sub_items) = registered.ast.items.iter().find_map(|&item| {
            match &registered.ast.stmt(item).value.kind {
                StmtKind::Sub { name: sname, items } if sname.value == sub => {
                    Some(items.as_slice())
                }
                _ => None,
            }
        }) else {
            return Err(missing_body(function.name.span));
        };
        sub_items
    } else {
        registered.ast.items.as_slice()
    };
    let Some((node, expected)) = items.iter().find_map(|&item| {
        let node = registered.ast.stmt(item);
        match &node.value.kind {
            StmtKind::Function(expected) if expected.name.value == name => Some((node, expected)),
            _ => None,
        }
    }) else {
        return Err(missing_body(function.name.span));
    };
    if function.is_meta == expected.is_meta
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
