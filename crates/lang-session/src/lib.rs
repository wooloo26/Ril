//! Lightweight package, compilation-unit, and driver contract types shared by
//! `lang-driver`, `lang-lsp`, `lang-cli`, and `lang-test`.
//!
//! Kept free of test-harness dependencies (`libtest-mimic`, `tempfile`) so production
//! binaries and the LSP never pull in test infrastructure.

#![forbid(unsafe_code)]

mod worker;

pub use worker::{WorkerError, run_worker};

use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    process::ExitStatus,
    str::FromStr,
    sync::Arc,
};

pub use lang_source::target::{CompileTarget, NoProfile};
use lang_source::{diag::Diagnostic, span::FileId};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Stage {
    Source,
    Lex,
    Parse,
    Hir,
    Type,
    Access,
    Mir,
    Run,
}

impl FromStr for Stage {
    type Err = String;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        match text {
            "source" => Ok(Self::Source),
            "lex" => Ok(Self::Lex),
            "parse" => Ok(Self::Parse),
            "hir" => Ok(Self::Hir),
            "type" | "ty" => Ok(Self::Type),
            "access" => Ok(Self::Access),
            "mir" => Ok(Self::Mir),
            "run" => Ok(Self::Run),
            _ => Err(format!("unknown compiler stage {text:?}")),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Unit {
    Bin,
    Lib,
    Cdylib,
    Snippet,
}

impl Unit {
    pub const fn is_library(self) -> bool {
        matches!(self, Self::Lib | Self::Cdylib)
    }

    const fn entry(self) -> &'static str {
        match self {
            Self::Bin | Self::Lib | Self::Cdylib | Self::Snippet => "pkg/main.ril",
        }
    }
}

impl FromStr for Unit {
    type Err = String;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        match text {
            "bin" => Ok(Self::Bin),
            "lib" => Ok(Self::Lib),
            "cdylib" => Ok(Self::Cdylib),
            "snippet" => Ok(Self::Snippet),
            _ => Err(format!("unknown unit kind {text:?}")),
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct VirtualFile {
    pub bytes: Vec<u8>,
    suite_lines: Vec<usize>,
}

impl VirtualFile {
    pub fn suite_line(&self, virtual_line: usize) -> Option<usize> {
        self.suite_lines.get(virtual_line.checked_sub(1)?).copied()
    }

    pub fn push(&mut self, text: &str, line: usize) {
        self.bytes.extend_from_slice(text.as_bytes());
        self.suite_lines.push(line);
    }

    pub fn append(&mut self, other: Self) {
        self.bytes.extend(other.bytes);
        self.suite_lines.extend(other.suite_lines);
    }

    pub fn set_bytes_at_line(&mut self, bytes: Vec<u8>, line: usize) {
        let lines = bytes.iter().filter(|&&b| b == b'\n').count() + 1;
        self.suite_lines = vec![line; lines];
        self.bytes = bytes;
    }
}

#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub struct FfiCSpec {
    pub pkg_root: PathBuf,
    pub module: Option<String>,
    pub sources: Vec<PathBuf>,
    pub include_dirs: Vec<PathBuf>,
    pub defines: Vec<String>,
    pub cflags: Vec<String>,
    pub libs: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct VirtualPackage {
    pub unit: Unit,
    pub files: BTreeMap<PathBuf, VirtualFile>,
    pub disk_paths: BTreeMap<PathBuf, PathBuf>,
    pub entry: PathBuf,
    pub budget: Option<u64>,
    pub resources: BTreeMap<(String, PathBuf), Arc<[u8]>>,
    pub resource_roots: BTreeMap<String, Vec<String>>,
    pub package_roots: BTreeMap<String, PathBuf>,
    pub package_names: BTreeMap<String, String>,
    pub dep_mounts: BTreeMap<(String, String), String>,
    pub ffi_c_specs: BTreeMap<String, Vec<FfiCSpec>>,
    pub resource_errors: BTreeMap<(String, String), String>,
    pub allow_resources: bool,
    pub target: CompileTarget,
    pub no: NoProfile,
    pub triple: Option<String>,
}

impl VirtualPackage {
    pub fn new(unit: Unit) -> Self {
        Self {
            unit,
            files: BTreeMap::new(),
            disk_paths: BTreeMap::new(),
            entry: unit.entry().into(),
            budget: None,
            resources: BTreeMap::new(),
            resource_roots: BTreeMap::from([(
                "pkg".to_owned(),
                vec!["assets".to_owned(), "resources".to_owned()],
            )]),
            package_roots: BTreeMap::new(),
            package_names: BTreeMap::new(),
            dep_mounts: BTreeMap::new(),
            ffi_c_specs: BTreeMap::new(),
            resource_errors: BTreeMap::new(),
            allow_resources: true,
            target: CompileTarget::Native,
            no: NoProfile::NONE,
            triple: None,
        }
    }

    pub fn insert(&mut self, path: PathBuf, bytes: Vec<u8>) {
        self.files.insert(
            path,
            VirtualFile {
                bytes,
                suite_lines: Vec::new(),
            },
        );
    }

    pub fn insert_resource(
        &mut self,
        mount: impl Into<String>,
        path: PathBuf,
        bytes: impl Into<Arc<[u8]>>,
    ) {
        self.resources.insert((mount.into(), path), bytes.into());
    }
}

#[derive(Clone, Debug, Default)]
pub struct CheckResult {
    pub diagnostics: Vec<Diagnostic>,
    pub signatures: BTreeMap<String, String>,
    pub file_paths: BTreeMap<FileId, PathBuf>,
}

impl CheckResult {
    pub fn unsupported(message: impl Into<String>) -> Self {
        Self {
            diagnostics: vec![Diagnostic::unsupported(message)],
            signatures: BTreeMap::new(),
            file_paths: BTreeMap::new(),
        }
    }
}

#[derive(Debug)]
pub struct ExecOutput {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub status: ExitStatus,
}

pub trait TestDriver: Send + Sync {
    fn check_stage(&self, pkg: &VirtualPackage, upto: Stage) -> CheckResult;

    fn check_compat(&self, _base: &VirtualPackage, _rev: &VirtualPackage) -> CheckResult {
        CheckResult::unsupported("compat check not enabled")
    }

    fn run_jit(&self, _pkg: &VirtualPackage) -> Result<ExecOutput, Vec<Diagnostic>> {
        Err(vec![Diagnostic::unsupported("jit not enabled")])
    }

    fn run_jit_isolated(&self, pkg: &VirtualPackage) -> Result<ExecOutput, Vec<Diagnostic>> {
        self.run_jit(pkg)
    }

    fn build_aot(&self, _pkg: &VirtualPackage, _out: &Path) -> Result<(), Vec<Diagnostic>> {
        Err(vec![Diagnostic::unsupported("aot not enabled")])
    }
}
