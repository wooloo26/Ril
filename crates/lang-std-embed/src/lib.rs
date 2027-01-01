//! Embedded Ril standard library sources (`std/*.ril`).
//!
//! Isolated in its own leaf crate so editing `std/*.ril` only recompiles this tiny
//! static-data crate instead of invalidating `lang-hir`, `lang-ty`, `lang-access`,
//! `lang-mir`, and all downstream crates.

#![forbid(unsafe_code)]

/// Embedded stdlib module descriptor `(module_name, import_key, virtual_path, source_text)`.
pub const STD_SOURCES: &[(&str, &str, &str, &str)] = &[
    (
        "Core",
        "std/core",
        "std/core.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/core.ril")),
    ),
    (
        "Ctl",
        "std/ctl",
        "std/ctl.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/ctl.ril")),
    ),
    (
        "Meta",
        "std/meta",
        "std/meta.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/meta.ril")),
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
        "Ffi",
        "std/ffi",
        "std/ffi.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/ffi.ril")),
    ),
    (
        "Option",
        "std/option",
        "std/option.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/option.ril")),
    ),
    (
        "Result",
        "std/result",
        "std/result.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/result.ril")),
    ),
    (
        "Bits",
        "std/bits",
        "std/bits.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/bits.ril")),
    ),
    (
        "Int",
        "std/int",
        "std/int.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/int.ril")),
    ),
    (
        "Float",
        "std/float",
        "std/float.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/float.ril")),
    ),
    (
        "Math",
        "std/math",
        "std/math.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/math.ril")),
    ),
    (
        "Endian",
        "std/endian",
        "std/endian.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/endian.ril")),
    ),
    (
        "NumberText",
        "std/number_text",
        "std/number_text.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/number_text.ril"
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
        "Deque",
        "std/deque",
        "std/deque.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/deque.ril")),
    ),
    (
        "Heap",
        "std/heap",
        "std/heap.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/heap.ril")),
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
        "Path",
        "std/path",
        "std/path.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/path.ril")),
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
        "Random",
        "std/random",
        "std/random.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/random.ril")),
    ),
    (
        "Fd",
        "std/fd",
        "std/fd.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/fd.ril")),
    ),
    (
        "Sys",
        "std/sys",
        "std/sys.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/sys.ril")),
    ),
    (
        "Parallel",
        "std/parallel",
        "std/parallel.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/parallel.ril"
        )),
    ),
    (
        "Sync",
        "std/sync",
        "std/sync.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/sync.ril")),
    ),
    (
        "Io",
        "std/io",
        "std/io.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/io.ril")),
    ),
    (
        "Env",
        "std/env",
        "std/env.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/env.ril")),
    ),
    (
        "Time",
        "std/time",
        "std/time.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/time.ril")),
    ),
    (
        "Fs",
        "std/fs",
        "std/fs.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/fs.ril")),
    ),
    (
        "Task",
        "std/task",
        "std/task.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/task.ril")),
    ),
    (
        "AsyncIo",
        "std/async_io",
        "std/async_io.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/async_io.ril"
        )),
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
        "Net",
        "std/net",
        "std/net.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/net.ril")),
    ),
    (
        "Os",
        "std/os",
        "std/os.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/os.ril")),
    ),
    (
        "Test",
        "std/test",
        "std/test.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/test.ril")),
    ),
    (
        "BitLayout",
        "std/bit_layout",
        "std/bit_layout.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/bit_layout.ril"
        )),
    ),
    (
        "Macro",
        "std/macro",
        "std/macro.ril",
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/macro.ril")),
    ),
    (
        "Template",
        "std/template",
        "std/template.ril",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/template.ril"
        )),
    ),
];
