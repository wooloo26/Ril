//! Modular C11 runtime header registry and single-header assembler.
//!
//! Each subsystem lives in its own standalone C11 header under `crates/lang-cgen-c/runtime/include/`
//! (verified by `clang`, `gcc`, `clangd`, and native ASan/UBSan C11 unit tests). At codegen time,
//! [`assemble_runtime_header`] concatenates only the headers required by `RuntimeFeatures` into a
//! single self-contained `ril_core_rt.h`.

use lang_mir as mir;
use mir::RuntimeFeatures;

struct CRuntimeModule {
    feature: RuntimeFeatures,
    source: &'static str,
}

/// Modular C11 runtime headers in strict topological dependency order.
const C_RUNTIME_MODULES: &[CRuntimeModule] = &[
    CRuntimeModule {
        feature: RuntimeFeatures::CORE,
        source: include_str!("../runtime/include/ril_rt_core.h"),
    },
    CRuntimeModule {
        feature: RuntimeFeatures::STR_BYTES,
        source: include_str!("../runtime/include/ril_rt_str.h"),
    },
    CRuntimeModule {
        feature: RuntimeFeatures::STDIO,
        source: include_str!("../runtime/include/ril_rt_stdio.h"),
    },
    CRuntimeModule {
        feature: RuntimeFeatures::MATH_FMT,
        source: include_str!("../runtime/include/ril_rt_math_fmt.h"),
    },
    CRuntimeModule {
        feature: RuntimeFeatures::FFI,
        source: include_str!("../runtime/include/ril_rt_ffi.h"),
    },
    CRuntimeModule {
        feature: RuntimeFeatures::SYS_BUF,
        source: include_str!("../runtime/include/ril_rt_sys_buf.h"),
    },
    CRuntimeModule {
        feature: RuntimeFeatures::ARENA,
        source: include_str!("../runtime/include/ril_rt_arena.h"),
    },
    CRuntimeModule {
        feature: RuntimeFeatures::COLLECTIONS,
        source: include_str!("../runtime/include/ril_rt_collections.h"),
    },
    CRuntimeModule {
        feature: RuntimeFeatures::OS_HOST,
        source: include_str!("../runtime/include/ril_rt_os_host.h"),
    },
    CRuntimeModule {
        feature: RuntimeFeatures::TIME,
        source: include_str!("../runtime/include/ril_rt_time.h"),
    },
    CRuntimeModule {
        feature: RuntimeFeatures::ATOMICS,
        source: include_str!("../runtime/include/ril_rt_atomics.h"),
    },
    CRuntimeModule {
        feature: RuntimeFeatures::PAR_SYNC,
        source: include_str!("../runtime/include/ril_rt_par_sync.h"),
    },
    CRuntimeModule {
        feature: RuntimeFeatures::AIO,
        source: include_str!("../runtime/include/ril_rt_aio.h"),
    },
    CRuntimeModule {
        feature: RuntimeFeatures::STATIC_IRQ,
        source: include_str!("../runtime/include/ril_rt_static_irq.h"),
    },
];

/// Assembles a standalone single-header `ril_core_rt.h` containing only the C11 runtime modules
/// required by `features.close_deps()`.
pub(crate) fn assemble_runtime_header(features: RuntimeFeatures) -> String {
    let active = features.close_deps();
    let mut out = String::with_capacity(32 * 1024);
    out.push_str(
        "/*\n * Ril Zero-GC Portable C11 Runtime (ril_core_rt.h)\n *\n \
         * Self-contained single-header runtime assembled on demand for `--target c` (`@no(gc)`).\n \
         * Zero GC, zero BigInt, zero coroutines, strict C11 (-std=c11 -Wall -Wextra -Werror -Wpedantic).\n */\n\
         #ifndef RIL_CORE_RT_H\n#define RIL_CORE_RT_H\n",
    );

    for module in C_RUNTIME_MODULES {
        if module.feature != RuntimeFeatures::CORE && !active.contains(module.feature) {
            continue;
        }
        let sliced = mir::slice_runtime_sections(module.source, active, "/*", "*/");
        out.push('\n');
        strip_internal_includes(&sliced, &mut out);
    }

    out.push_str("\n#endif /* RIL_CORE_RT_H */\n");
    out
}

/// Strips internal `#include "ril_rt_*.h"` directives when flattening headers into `ril_core_rt.h`.
fn strip_internal_includes(src: &str, out: &mut String) {
    for line in src.split_inclusive('\n') {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("#include")
            && rest.trim_start().starts_with("\"ril_rt_")
        {
            continue;
        }
        out.push_str(line);
    }
    if !src.ends_with('\n') {
        out.push('\n');
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn assembled_headers_strip_all_internal_includes_and_keep_guard() {
        let mut cases = vec![RuntimeFeatures::CORE, RuntimeFeatures::ALL];
        for &(_, feat) in RuntimeFeatures::ALL_NAMED {
            cases.push(feat);
        }
        for feat in cases {
            let hdr = assemble_runtime_header(feat);
            assert!(hdr.contains("#ifndef RIL_CORE_RT_H\n#define RIL_CORE_RT_H\n"));
            assert!(hdr.ends_with("#endif /* RIL_CORE_RT_H */\n"));
            assert!(
                !hdr.contains("\"ril_rt_"),
                "assembled header leaked internal include for features={feat:?}"
            );
        }
    }
}
