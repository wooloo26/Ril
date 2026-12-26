//! Modular Python 3.12+ runtime registry and single-file bundler.
//!
//! Each subsystem lives in its own strictly-typed module under
//! `crates/lang-cgen-py/runtime/ril_rt/` (verified by `mypy --strict`, `ruff`, and `pytest`).
//! At codegen time, [`assemble_runtime`] concatenates only the modules required by
//! `RuntimeFeatures` into a zero-dependency standalone Python 3.12+ runtime preamble.

use std::collections::BTreeSet;

use lang_mir::{RuntimeFeatures, slice_runtime_sections};

struct PyRuntimeModule {
    feature: RuntimeFeatures,
    source: &'static str,
}

/// Modular Python 3.12+ runtime modules in strict topological dependency order.
/// Note: `host_time` precedes `conc` because `conc` calls `_op_time_now_ns`/`_op_time_sleep_ms`.
const PY_RUNTIME_MODULES: &[PyRuntimeModule] = &[
    PyRuntimeModule {
        feature: RuntimeFeatures::CORE,
        source: include_str!("../runtime/ril_rt/values.py"),
    },
    PyRuntimeModule {
        feature: RuntimeFeatures::CORE,
        source: include_str!("../runtime/ril_rt/vm.py"),
    },
    PyRuntimeModule {
        feature: RuntimeFeatures::MATH_FMT,
        source: include_str!("../runtime/ril_rt/math_fmt.py"),
    },
    PyRuntimeModule {
        feature: RuntimeFeatures::STR_BYTES,
        source: include_str!("../runtime/ril_rt/str_bytes.py"),
    },
    PyRuntimeModule {
        feature: RuntimeFeatures::COLLECTIONS,
        source: include_str!("../runtime/ril_rt/collections.py"),
    },
    PyRuntimeModule {
        feature: RuntimeFeatures::DERIVE,
        source: include_str!("../runtime/ril_rt/derive.py"),
    },
    PyRuntimeModule {
        feature: RuntimeFeatures::ARENA,
        source: include_str!("../runtime/ril_rt/arena.py"),
    },
    PyRuntimeModule {
        feature: RuntimeFeatures::SYS_BUF,
        source: include_str!("../runtime/ril_rt/sys_buf.py"),
    },
    PyRuntimeModule {
        feature: RuntimeFeatures::ATOMICS,
        source: include_str!("../runtime/ril_rt/atomics.py"),
    },
    PyRuntimeModule {
        feature: RuntimeFeatures::PAR_SYNC,
        source: include_str!("../runtime/ril_rt/par_sync.py"),
    },
    PyRuntimeModule {
        feature: RuntimeFeatures::STDIO,
        source: include_str!("../runtime/ril_rt/host_stdio.py"),
    },
    PyRuntimeModule {
        feature: RuntimeFeatures::TIME,
        source: include_str!("../runtime/ril_rt/host_time.py"),
    },
    PyRuntimeModule {
        feature: RuntimeFeatures::CONC,
        source: include_str!("../runtime/ril_rt/conc.py"),
    },
    PyRuntimeModule {
        feature: RuntimeFeatures::OS_HOST,
        source: include_str!("../runtime/ril_rt/host_os.py"),
    },
    PyRuntimeModule {
        feature: RuntimeFeatures::NET,
        source: include_str!("../runtime/ril_rt/host_net.py"),
    },
    PyRuntimeModule {
        feature: RuntimeFeatures::FFI,
        source: include_str!("../runtime/ril_rt/ffi.py"),
    },
];

/// Assembles a standalone single-file Python 3.12+ runtime containing only the modules required
/// by `features.close_deps()`.
pub(crate) fn assemble_runtime(features: RuntimeFeatures) -> String {
    let active = features.close_deps();
    let mut out = String::with_capacity(24 * 1024);
    out.push_str("# Embedded Ril Python 3.12+ Runtime\n");
    out.push_str("from __future__ import annotations\n");

    let mut seen_imports: BTreeSet<String> = BTreeSet::new();

    for module in PY_RUNTIME_MODULES {
        if module.feature != RuntimeFeatures::CORE && !active.contains(module.feature) {
            continue;
        }
        // Slice `@ril-section` markers FIRST so conditional imports/blocks never confuse stripping.
        let sliced = slice_runtime_sections(module.source, active, "#", "");
        out.push('\n');
        flatten_py_module(&sliced, &mut seen_imports, &mut out);
    }

    out
}

/// Strips package-only boilerplate (`from __future__`, leading module docstring, relative `from .`
/// imports, `if TYPE_CHECKING:` blocks, and `TYPE_CHECKING` from `from typing import ...`), and
/// deduplicates exact column-0 stdlib import lines across bundled modules.
#[allow(clippy::panic, reason = "embedded runtime module invariant")]
fn flatten_py_module(src: &str, seen_imports: &mut BTreeSet<String>, out: &mut String) {
    let lines: Vec<&str> = src.lines().collect();
    let mut i = 0usize;

    // Skip optional leading single-line module docstring (`"""..."""`)
    if let Some(first) = lines.first() {
        let t = first.trim();
        if t.starts_with("\"\"\"") && t.ends_with("\"\"\"") && t.len() >= 6 {
            i = 1;
        }
    }

    while let Some(&line) = lines.get(i) {
        let trimmed = line.trim();

        // Forbid indented lazy relative imports (stripping them could leave an empty block).
        if !line.is_empty()
            && (line.starts_with(' ') || line.starts_with('\t'))
            && trimmed.starts_with("from .")
        {
            panic!("indented relative import is forbidden in bundled ril_rt module: `{line}`");
        }

        // Column-0 directives
        if !line.starts_with(' ') && !line.starts_with('\t') {
            if trimmed == "from __future__ import annotations" {
                i += 1;
                continue;
            }

            // Relative intra-package imports (`from .mod import ...`, single- or multi-line)
            if trimmed.starts_with("from .") {
                if trimmed.contains('(') && !trimmed.contains(')') {
                    i += 1;
                    while let Some(&next) = lines.get(i) {
                        if next.contains(')') {
                            break;
                        }
                        i += 1;
                    }
                }
                i += 1;
                continue;
            }

            // `if TYPE_CHECKING:` block — skip all indented, blank, and comment lines inside it.
            if trimmed == "if TYPE_CHECKING:" {
                i += 1;
                while let Some(&next) = lines.get(i) {
                    let nt = next.trim();
                    if nt.is_empty()
                        || next.starts_with(' ')
                        || next.starts_with('\t')
                        || nt.starts_with('#')
                    {
                        i += 1;
                    } else {
                        break;
                    }
                }
                continue;
            }

            // Strip `TYPE_CHECKING` from `from typing import ...` (standalone or ruff-merged).
            if let Some(rest) = trimmed.strip_prefix("from typing import ")
                && rest.contains("TYPE_CHECKING")
            {
                let cleaned = strip_type_checking_import(rest);
                if let Some(stmt) = cleaned
                    && seen_imports.insert(stmt.clone())
                {
                    out.push_str(&stmt);
                    out.push('\n');
                }
                i += 1;
                continue;
            }

            // Deduplicate exact column-0 stdlib `import ...` and single-line `from ... import ...`
            if (trimmed.starts_with("import ") || trimmed.starts_with("from "))
                && !trimmed.contains('(')
            {
                let key = trimmed.to_owned();
                if seen_imports.insert(key) {
                    out.push_str(line);
                    out.push('\n');
                }
                i += 1;
                continue;
            }
        }

        out.push_str(line);
        out.push('\n');
        i += 1;
    }
}

fn strip_type_checking_import(rest: &str) -> Option<String> {
    let items: Vec<&str> = rest
        .split(',')
        .map(str::trim)
        .filter(|item| !item.is_empty() && *item != "TYPE_CHECKING")
        .collect();
    if items.is_empty() {
        None
    } else {
        Some(format!("from typing import {}", items.join(", ")))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flatten_strips_future_relative_multiline_and_type_checking() {
        let sample = "\
\"\"\"Docstring.\"\"\"
from __future__ import annotations

import math
from typing import TYPE_CHECKING, Any, Protocol

from .values import (
    _UNIT,
    _RilStr,
)
from . import vm

if TYPE_CHECKING:
    from .vm import _RilRuntime

    # blank line + comment inside TYPE_CHECKING

def _op_demo(rt: _RilRuntime) -> Any:
    return math.isnan(0.0)
";
        let mut seen = BTreeSet::new();
        let mut out = String::new();
        flatten_py_module(sample, &mut seen, &mut out);
        assert!(out.contains("import math\n"));
        assert!(out.contains("from typing import Any, Protocol\n"));
        assert!(!out.contains("TYPE_CHECKING"));
        assert!(!out.contains("from ."));
        assert!(!out.contains("__future__"));
        assert!(out.contains("def _op_demo(rt: _RilRuntime) -> Any:\n"));
    }

    #[test]
    fn assembled_runtime_has_single_future_import_and_no_relative_imports() {
        let mut cases = vec![RuntimeFeatures::CORE, RuntimeFeatures::ALL];
        for &(_, feat) in RuntimeFeatures::ALL_NAMED {
            cases.push(feat);
        }
        for feat in cases {
            let py = assemble_runtime(feat);
            assert_eq!(
                py.matches("from __future__ import annotations").count(),
                1,
                "expected single __future__ import for {feat:?}"
            );
            assert!(
                !py.contains("\nfrom ."),
                "leaked relative import for {feat:?}"
            );
            assert!(
                !py.contains("if TYPE_CHECKING:"),
                "leaked TYPE_CHECKING block for {feat:?}"
            );
        }
    }
}
