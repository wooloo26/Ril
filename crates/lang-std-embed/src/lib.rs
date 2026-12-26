//! Embedded Ril standard library sources (`std/*.ril`).
//!
//! Isolated in its own leaf crate so editing `std/*.ril` only recompiles this tiny
//! static-data crate instead of invalidating `lang-hir`, `lang-ty`, `lang-access`,
//! `lang-mir`, and all downstream crates.

#![forbid(unsafe_code)]

/// Embedded stdlib module descriptor `(module_name, import_key, virtual_path, source_text)`.
pub const STD_SOURCES: &[(&str, &str, &str, &str)] = &[
    (
        "Prim",
        "std/prim",
        "std/prim.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/prim.ril")),
    ),
    (
        "Ctl",
        "std/ctl",
        "std/ctl.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/ctl.ril")),
    ),
    (
        "Eff",
        "std/eff",
        "std/eff.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/eff.ril")),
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
        "Ffi",
        "std/ffi",
        "std/ffi.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/ffi.ril")),
    ),
    (
        "Sys",
        "std/sys",
        "std/sys.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/sys.ril")),
    ),
    (
        "Par",
        "std/par",
        "std/par.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/par.ril")),
    ),
    (
        "Sync",
        "std/sync",
        "std/sync.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/sync.ril")),
    ),
    (
        "Time",
        "std/time",
        "std/time.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/time.ril")),
    ),
    (
        "Conc",
        "std/conc",
        "std/conc.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/conc.ril")),
    ),
    (
        "Aio",
        "std/aio",
        "std/aio.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/aio.ril")),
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
        "Cli",
        "std/cli",
        "std/cli.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/cli.ril")),
    ),
    (
        "Crypto",
        "std/crypto",
        "std/crypto.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/crypto.ril")),
    ),
    (
        "Diff",
        "std/diff",
        "std/diff.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/diff.ril")),
    ),
    (
        "Net",
        "std/net",
        "std/net.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/net.ril")),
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
