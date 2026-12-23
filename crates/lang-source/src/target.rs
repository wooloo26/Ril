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
    /// Portable C11 zero-GC target (requires `runtime = "nogc"`).
    C,
    /// JavaScript ESM target for Node.js / Bun / Deno / Electron main process.
    JsNode,
    /// JavaScript ESM target for Browser / WebWorker / Electron renderer process.
    JsBrowser,
}

/// Runtime memory profile for native compilation units (`runtime = "gc" | "nogc"`).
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
pub enum RuntimeProfile {
    /// Standard Ril garbage-collected runtime (Immix GC, BigInt, `ctl` coroutines).
    #[default]
    Gc,
    /// Zero-GC system runtime (enforces `@no(gc)` on entrypoints/exports and links `lang-rt-nogc`).
    NoGc,
}

impl RuntimeProfile {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Gc => "gc",
            Self::NoGc => "nogc",
        }
    }

    pub const fn is_nogc(self) -> bool {
        matches!(self, Self::NoGc)
    }
}

impl fmt::Display for RuntimeProfile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl FromStr for RuntimeProfile {
    type Err = String;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        match text {
            "gc" => Ok(Self::Gc),
            "nogc" => Ok(Self::NoGc),
            _ => Err(format!(
                "unknown runtime {text:?} (expected 'gc' or 'nogc')"
            )),
        }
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
    /// Canonical target path string (e.g. `"native"`, `"c"`, `"js/node"`, `"js/browser"`).
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Native => "native",
            Self::C => "c",
            Self::JsNode => "js/node",
            Self::JsBrowser => "js/browser",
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

    /// Default runtime memory profile for this target (`nogc` for `c`, `gc` otherwise).
    pub const fn default_runtime(self) -> RuntimeProfile {
        match self {
            Self::C => RuntimeProfile::NoGc,
            Self::Native | Self::JsNode | Self::JsBrowser => RuntimeProfile::Gc,
        }
    }

    /// Returns `true` when this target provides OS host capabilities (`fs`, `env`, `process`, `os`).
    pub const fn has_os_host(self) -> bool {
        matches!(self, Self::Native | Self::JsNode)
    }

    /// Returns `true` when this target supports synchronous host sleep.
    pub const fn has_sync_sleep(self) -> bool {
        matches!(self, Self::Native | Self::JsNode)
    }

    /// Returns `true` when this target supports synchronous stdin reading.
    pub const fn has_stdin(self) -> bool {
        matches!(self, Self::Native | Self::JsNode)
    }

    /// Returns `true` when executable entrypoints (`fn main`) may declare `@Ffi::Async`.
    pub const fn allows_async_entry(self) -> bool {
        self.is_js()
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

    /// Validates that `runtime` is supported on this compilation target.
    pub fn validate_runtime(self, runtime: RuntimeProfile) -> Result<(), String> {
        if self.is_c() && !runtime.is_nogc() {
            return Err(
                "target = \"c\" requires runtime = \"nogc\" (GC runtime is forbidden on C target)"
                    .to_owned(),
            );
        }
        if runtime.is_nogc() && self.is_js() {
            return Err(format!(
                "runtime = \"nogc\" is only supported on target = \"native\" or \"c\" (got target = \"{}\")",
                self.as_str()
            ));
        }
        Ok(())
    }

    /// Returns `true` when a `decl <path> { ... }` block applies to this target.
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
    pub const fn platform_os(self) -> &'static str {
        match self {
            Self::Native | Self::C => std::env::consts::OS,
            Self::JsNode => "js/node",
            Self::JsBrowser => "js/browser",
        }
    }

    /// Value reported by `Platform::ARCH` during compile-time evaluation.
    pub const fn platform_arch(self) -> &'static str {
        match self {
            Self::Native | Self::C => std::env::consts::ARCH,
            Self::JsNode | Self::JsBrowser => "js",
        }
    }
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
            _ => Err(format!(
                "unknown target {text:?} (expected 'native', 'c', 'js/node', or 'js/browser')"
            )),
        }
    }
}
