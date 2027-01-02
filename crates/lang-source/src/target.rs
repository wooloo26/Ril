use std::{fmt, str::FromStr};

/// Compilation target identifying the target language and host runtime profile.
#[derive(
    Clone,
    Copy,
    Debug,
    Default,
    Eq,
    Hash,
    Ord,
    PartialEq,
    PartialOrd,
    serde::Serialize,
    serde::Deserialize,
)]
pub enum CompileTarget {
    /// Cranelift native executable/JIT target with full OS host capabilities.
    #[default]
    Native,
    /// Portable C11 zero-GC target (implicitly includes `"gc"` in `no`).
    C,
    /// JavaScript ESM target for Node.js / Bun / Deno / Electron main process.
    JsNode,
    /// JavaScript ESM target for Browser / WebWorker / Electron renderer process.
    JsBrowser,
    /// Python 3.12+ target with generator trampoline, `asyncio` interop, and `.pyi` contracts.
    Py,
}

/// Built-in lowercase package/CLI forbidden behavior set (`no = ["gc", "io", ...]`).
#[derive(
    Clone,
    Copy,
    Debug,
    Default,
    Eq,
    Hash,
    Ord,
    PartialEq,
    PartialOrd,
    serde::Serialize,
    serde::Deserialize,
)]
pub struct NoProfile {
    pub gc: bool,
    pub alloc: bool,
    pub io: bool,
    pub ctl: bool,
    pub block: bool,
    pub panic: bool,
    pub abort: bool,
    pub diverge: bool,
}

impl NoProfile {
    pub const ATOM_NAMES: &[&str] = &[
        "gc", "alloc", "io", "ctl", "block", "panic", "abort", "diverge", "all",
    ];

    pub const CLI_ATOMS_CSV: &str = "gc,alloc,io,ctl,block,panic,abort,diverge,all";

    pub const NONE: Self = Self {
        gc: false,
        alloc: false,
        io: false,
        ctl: false,
        block: false,
        panic: false,
        abort: false,
        diverge: false,
    };

    pub const NOGC: Self = Self {
        gc: true,
        alloc: false,
        io: false,
        ctl: false,
        block: false,
        panic: false,
        abort: false,
        diverge: false,
    };

    pub const NOALLOC: Self = Self {
        gc: true,
        alloc: true,
        io: false,
        ctl: false,
        block: false,
        panic: false,
        abort: false,
        diverge: false,
    };

    pub const ALL: Self = Self {
        gc: true,
        alloc: true,
        io: true,
        ctl: true,
        block: true,
        panic: true,
        abort: true,
        diverge: true,
    };

    pub const fn is_nogc(self) -> bool {
        self.gc || self.alloc
    }

    pub const fn is_empty(self) -> bool {
        !(self.gc
            || self.alloc
            || self.io
            || self.ctl
            || self.block
            || self.panic
            || self.abort
            || self.diverge)
    }

    pub const fn union(self, other: Self) -> Self {
        let alloc = self.alloc || other.alloc;
        Self {
            gc: self.gc || other.gc || alloc,
            alloc,
            io: self.io || other.io,
            ctl: self.ctl || other.ctl,
            block: self.block || other.block,
            panic: self.panic || other.panic,
            abort: self.abort || other.abort,
            diverge: self.diverge || other.diverge,
        }
    }

    pub fn parse_atom(atom: &str) -> Result<Self, String> {
        match atom {
            "gc" => Ok(Self {
                gc: true,
                ..Self::NONE
            }),
            "alloc" => Ok(Self {
                gc: true,
                alloc: true,
                ..Self::NONE
            }),
            "io" => Ok(Self {
                io: true,
                ..Self::NONE
            }),
            "ctl" => Ok(Self {
                ctl: true,
                ..Self::NONE
            }),
            "block" => Ok(Self {
                block: true,
                ..Self::NONE
            }),
            "panic" => Ok(Self {
                panic: true,
                ..Self::NONE
            }),
            "abort" => Ok(Self {
                abort: true,
                ..Self::NONE
            }),
            "diverge" => Ok(Self {
                diverge: true,
                ..Self::NONE
            }),
            "all" => Ok(Self::ALL),
            _ => Err(format!(
                "unknown built-in behavior {atom:?} in `no` (expected 'gc', 'alloc', 'io', 'ctl', 'block', 'panic', 'abort', 'diverge', or 'all')"
            )),
        }
    }

    pub fn parse_csv(raw: &str) -> Result<Self, String> {
        let mut out = Self::NONE;
        let mut any = false;
        for item in raw.split(',').map(str::trim) {
            if item.is_empty() {
                return Err(format!(
                    "empty entry in `--no {raw}` (expected 'gc', 'alloc', 'io', 'ctl', 'block', 'panic', 'abort', 'diverge', or 'all')"
                ));
            }
            out = out.union(Self::parse_atom(item)?);
            any = true;
        }
        if !any {
            return Err(
                "expected at least one built-in behavior in `--no` ('gc', 'alloc', 'io', 'ctl', 'block', 'panic', 'abort', 'diverge', or 'all')"
                    .to_owned(),
            );
        }
        Ok(out)
    }

    pub fn from_atoms<I, S>(atoms: I) -> Result<Self, String>
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        let mut out = Self::NONE;
        for atom in atoms {
            out = out.union(Self::parse_atom(atom.as_ref())?);
        }
        Ok(out)
    }

    pub fn names(self) -> Vec<&'static str> {
        let mut out = Vec::new();
        if self.gc {
            out.push("gc");
        }
        if self.alloc {
            out.push("alloc");
        }
        if self.io {
            out.push("io");
        }
        if self.ctl {
            out.push("ctl");
        }
        if self.block {
            out.push("block");
        }
        if self.panic {
            out.push("panic");
        }
        if self.abort {
            out.push("abort");
        }
        if self.diverge {
            out.push("diverge");
        }
        out
    }

    /// Canonical runtime ABI label stored in `.rili` interfaces (`"nogc"` or `"gc"`).
    pub const fn runtime_abi_label(self) -> &'static str {
        if self.is_nogc() { "nogc" } else { "gc" }
    }
}

impl fmt::Display for NoProfile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.names().join(", "))
    }
}

impl FromStr for NoProfile {
    type Err = String;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse_csv(text)
    }
}

/// Host capability requirement for target-gated standard library primitives.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TargetCapability {
    /// Available on every compilation target.
    All,
    /// Requires OS host capabilities (filesystem, env, subprocesses).
    OsHost,
    /// Requires synchronous blocking sleep (`Time::Sleep` host bridge).
    SyncSleep,
    /// Requires synchronous standard input (`Io::Input` host bridge).
    Stdin,
    /// Requires native system runtime capabilities (`std/sys` manual allocation & raw fd I/O).
    NativeSys,
}

impl CompileTarget {
    pub const ALL: &[Self] = &[
        Self::Native,
        Self::C,
        Self::JsNode,
        Self::JsBrowser,
        Self::Py,
    ];

    pub const CLI_VALUE_NAME: &str = "native|c|js/node|js/browser|py";

    /// Canonical target path string (e.g. `"native"`, `"c"`, `"js/node"`, `"js/browser"`, `"py"`).
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Native => "native",
            Self::C => "c",
            Self::JsNode => "js/node",
            Self::JsBrowser => "js/browser",
            Self::Py => "py",
        }
    }

    /// Returns `true` when compiling to the zero-GC C11 target.
    pub const fn is_c(self) -> bool {
        matches!(self, Self::C)
    }

    /// Returns `true` when compiling to any JavaScript target (`js/node` or `js/browser`).
    pub const fn is_js(self) -> bool {
        matches!(self, Self::JsNode | Self::JsBrowser)
    }

    /// Returns `true` when compiling to the Python 3 target (`py`).
    pub const fn is_py(self) -> bool {
        matches!(self, Self::Py)
    }

    /// Default forbidden behavior set for this target (`gc` for `c`, empty otherwise).
    pub const fn default_no(self) -> NoProfile {
        match self {
            Self::C => NoProfile::NOGC,
            Self::Native | Self::JsNode | Self::JsBrowser | Self::Py => NoProfile::NONE,
        }
    }

    /// Returns `true` when this target provides OS host capabilities (`fs`, `env`, `process`, `os`).
    pub const fn has_os_host(self) -> bool {
        matches!(self, Self::Native | Self::JsNode | Self::Py)
    }

    /// Returns `true` when this target supports synchronous host sleep.
    pub const fn has_sync_sleep(self) -> bool {
        matches!(self, Self::Native | Self::JsNode | Self::Py)
    }

    /// Returns `true` when this target supports synchronous stdin reading.
    pub const fn has_stdin(self) -> bool {
        matches!(self, Self::Native | Self::JsNode | Self::Py)
    }

    /// Returns `true` when executable entrypoints (`fn main`) may declare `@Ffi::Async`.
    pub const fn allows_async_entry(self) -> bool {
        self.is_js() || self.is_py()
    }

    /// Returns `true` when this target satisfies `capability`.
    pub const fn supports(self, capability: TargetCapability) -> bool {
        match capability {
            TargetCapability::All => true,
            TargetCapability::OsHost => self.has_os_host(),
            TargetCapability::SyncSleep => self.has_sync_sleep(),
            TargetCapability::Stdin => self.has_stdin(),
            TargetCapability::NativeSys => matches!(self, Self::Native | Self::C),
        }
    }

    /// Validates that `no` is supported on this compilation target.
    pub fn validate_no(self, no: NoProfile) -> Result<(), String> {
        if self.is_c() && !no.is_nogc() {
            return Err(
                "target = \"c\" requires \"gc\" in `no` (GC runtime is forbidden on C target)"
                    .to_owned(),
            );
        }
        if no.is_nogc() && (self.is_js() || self.is_py()) {
            return Err(format!(
                "\"gc\" in `no` is only supported on target = \"native\" or \"c\" (got target = \"{}\")",
                self.as_str()
            ));
        }
        Ok(())
    }

    /// Returns `true` when `pattern` is a recognized target or prefix for `Platform::Targets`.
    pub fn is_known_target_pattern(pattern: &str) -> bool {
        matches!(
            pattern,
            "native" | "c" | "js" | "js/node" | "js/browser" | "py"
        )
    }

    /// Returns `true` when this target matches a `Platform::Targets` pattern.
    /// Exact target names match themselves, and parent prefixes (such as `"js"`) match
    /// all nested child targets (`"js/node"`, `"js/browser"`).
    pub fn matches_target_pattern(self, pattern: &str) -> bool {
        let active = self.as_str();
        active == pattern
            || active
                .strip_prefix(pattern)
                .is_some_and(|rest| rest.starts_with('/'))
    }

    /// Returns `true` when a `use <target> as Name { ... }` block applies to this target.
    ///
    /// Parent prefixes match their child targets (`"js"` matches both `"js/node"` and `"js/browser"`),
    /// and `"c"` applies to both `--target c` and Cranelift `--target native`.
    pub fn matches_decl_target(self, decl_path: &str) -> bool {
        if decl_path == "c" && matches!(self, Self::C | Self::Native) {
            return true;
        }
        let active = self.as_str();
        active == decl_path
            || active
                .strip_prefix(decl_path)
                .is_some_and(|rest| rest.starts_with('/'))
    }

    /// Value reported by `Platform::OS` during compile-time evaluation.
    pub fn platform_os(self) -> &'static str {
        self.platform_os_for(None)
    }

    /// Value reported by `Platform::OS` for an optional explicit target triple.
    pub fn platform_os_for(self, triple: Option<&str>) -> &'static str {
        match self {
            Self::Native | Self::C => triple
                .and_then(|t| parse_triple_os_arch(t).ok().map(|(os, _)| os))
                .unwrap_or(std::env::consts::OS),
            Self::JsNode => "js/node",
            Self::JsBrowser => "js/browser",
            Self::Py => "py",
        }
    }

    /// Value reported by `Platform::ARCH` during compile-time evaluation.
    pub fn platform_arch(self) -> &'static str {
        self.platform_arch_for(None)
    }

    /// Value reported by `Platform::ARCH` for an optional explicit target triple.
    pub fn platform_arch_for(self, triple: Option<&str>) -> &'static str {
        match self {
            Self::Native => triple
                .and_then(|t| parse_triple_info(t, false).ok().map(|i| i.arch))
                .unwrap_or(std::env::consts::ARCH),
            Self::C => triple
                .and_then(|t| parse_triple_info(t, true).ok().map(|i| i.arch))
                .unwrap_or(std::env::consts::ARCH),
            Self::JsNode | Self::JsBrowser => "js",
            Self::Py => "py",
        }
    }

    /// Value reported by `Platform::IS_LITTLE_ENDIAN` for an optional explicit target triple.
    pub fn platform_is_little_endian_for(self, triple: Option<&str>) -> bool {
        match self {
            Self::Native => triple
                .and_then(|t| parse_triple_info(t, false).ok().map(|i| i.is_little_endian))
                .unwrap_or(cfg!(target_endian = "little")),
            Self::C => triple
                .and_then(|t| parse_triple_info(t, true).ok().map(|i| i.is_little_endian))
                .unwrap_or(cfg!(target_endian = "little")),
            Self::JsNode | Self::JsBrowser | Self::Py => true,
        }
    }

    /// Value reported by `Platform::POINTER_WIDTH` (in bits) for an optional explicit target triple.
    pub fn platform_pointer_width_for(self, triple: Option<&str>) -> i64 {
        match self {
            Self::Native => triple
                .and_then(|t| parse_triple_info(t, false).ok().map(|i| i.pointer_width))
                .unwrap_or(i64::from(usize::BITS)),
            Self::C => triple
                .and_then(|t| parse_triple_info(t, true).ok().map(|i| i.pointer_width))
                .unwrap_or(i64::from(usize::BITS)),
            Self::JsNode | Self::JsBrowser | Self::Py => 64,
        }
    }
}

/// Parsed target-triple properties for compile-time `Platform::*` evaluation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TripleInfo {
    pub os: &'static str,
    pub arch: &'static str,
    pub is_little_endian: bool,
    pub pointer_width: i64,
}

/// Parses a standard Rust/LLVM target triple (`<arch>-<vendor>-<os>(-<env>)?`) into canonical
/// target metadata, optionally allowing 32-bit architectures (for `--target c`).
pub fn parse_triple_info(triple: &str, allow_32bit: bool) -> Result<TripleInfo, String> {
    let parts: Vec<&str> = triple.split('-').collect();
    let [arch_raw, _, os_raw, ..] = parts.as_slice() else {
        return Err(format!(
            "invalid target triple {triple:?} (expected '<arch>-<vendor>-<os>[-<env>]', e.g. 'aarch64-unknown-linux-gnu')"
        ));
    };
    let (arch, is_little_endian, pointer_width) = match *arch_raw {
        "x86_64" | "x86_64h" | "amd64" => ("x86_64", true, 64),
        "aarch64" | "arm64" => ("aarch64", true, 64),
        "aarch64_be" => ("aarch64", false, 64),
        "riscv64" | "riscv64gc" | "riscv64imac" => ("riscv64", true, 64),
        "s390x" => ("s390x", false, 64),
        "powerpc64" => ("powerpc64", false, 64),
        "powerpc64le" => ("powerpc64le", true, 64),
        "i386" | "i586" | "i686" => {
            if !allow_32bit {
                return Err(format!(
                    "the Ril native Cranelift ABI requires a 64-bit target triple (got '{triple}'); use '--target c --freestanding' for 32-bit MCUs"
                ));
            }
            ("x86", true, 32)
        }
        "arm" | "armv6" | "armv7" | "armv7a" | "thumbv6m" | "thumbv7em" | "thumbv7m"
        | "thumbv8m" => {
            if !allow_32bit {
                return Err(format!(
                    "the Ril native Cranelift ABI requires a 64-bit target triple (got '{triple}'); use '--target c --freestanding' for 32-bit MCUs"
                ));
            }
            ("arm", true, 32)
        }
        "riscv32" | "riscv32i" | "riscv32imac" | "riscv32imc" => {
            if !allow_32bit {
                return Err(format!(
                    "the Ril native Cranelift ABI requires a 64-bit target triple (got '{triple}'); use '--target c --freestanding' for 32-bit MCUs"
                ));
            }
            ("riscv32", true, 32)
        }
        "wasm32" => {
            if !allow_32bit {
                return Err(format!(
                    "the Ril native Cranelift ABI requires a 64-bit target triple (got '{triple}'); use '--target c --freestanding' for 32-bit MCUs"
                ));
            }
            ("wasm32", true, 32)
        }
        other => {
            return Err(format!(
                "unsupported native architecture {other:?} in target triple {triple:?} (supported: x86_64, aarch64, riscv64, s390x)"
            ));
        }
    };
    let os_raw = *os_raw;
    let os = if os_raw == "linux" || os_raw.starts_with("linux") {
        "linux"
    } else if os_raw == "darwin" || os_raw.starts_with("darwin") || os_raw == "macos" {
        "macos"
    } else if os_raw == "windows" || os_raw.starts_with("windows") {
        "windows"
    } else if os_raw == "freebsd" || os_raw.starts_with("freebsd") {
        "freebsd"
    } else if os_raw == "netbsd" || os_raw.starts_with("netbsd") {
        "netbsd"
    } else if os_raw == "openbsd" || os_raw.starts_with("openbsd") {
        "openbsd"
    } else if os_raw == "none" {
        "none"
    } else {
        return Err(format!(
            "unsupported operating system {os_raw:?} in target triple {triple:?}"
        ));
    };
    Ok(TripleInfo {
        os,
        arch,
        is_little_endian,
        pointer_width,
    })
}

/// Parses a standard Rust/LLVM target triple (`<arch>-<vendor>-<os>(-<env>)?`) into canonical
/// `(Platform::OS, Platform::ARCH)` values, rejecting 32-bit architectures for the 64-bit native ABI.
pub fn parse_triple_os_arch(triple: &str) -> Result<(&'static str, &'static str), String> {
    parse_triple_info(triple, false).map(|info| (info.os, info.arch))
}

impl fmt::Display for CompileTarget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl FromStr for CompileTarget {
    type Err = String;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        match text {
            "native" => Ok(Self::Native),
            "c" => Ok(Self::C),
            "js/node" => Ok(Self::JsNode),
            "js/browser" => Ok(Self::JsBrowser),
            "py" => Ok(Self::Py),
            _ => Err(format!(
                "unknown target {text:?} (expected 'native', 'c', 'js/node', 'js/browser', or 'py')"
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{CompileTarget, NoProfile};

    #[test]
    fn compile_target_and_no_profile_metadata_tables_roundtrip() {
        let joined_targets = CompileTarget::ALL
            .iter()
            .map(|t| t.as_str())
            .collect::<Vec<_>>()
            .join("|");
        assert_eq!(joined_targets, CompileTarget::CLI_VALUE_NAME);
        for &target in CompileTarget::ALL {
            assert_eq!(target.as_str().parse::<CompileTarget>(), Ok(target));
        }

        assert_eq!(NoProfile::ATOM_NAMES.join(","), NoProfile::CLI_ATOMS_CSV);
        for &atom in NoProfile::ATOM_NAMES {
            assert!(NoProfile::parse_atom(atom).is_ok(), "atom {atom:?}");
        }
    }
}
