//! Modular JavaScript runtime registry and on-demand inlined ESM bundler.
//!
//! Runtime modules are compiled from TypeScript under `crates/lang-cgen-js/npm/packages/runtime/src/`
//! and synced into `crates/lang-cgen-js/runtime/*.js`. When `--inline-runtime` is enabled, only the
//! modules required by `RuntimeFeatures` and `CompileTarget` are flattened into the emitted `.mjs`.

use lang_mir::{RuntimeFeatures, slice_runtime_sections};
use lang_source::target::CompileTarget;

const RT_VALUES_JS: &str = include_str!("../runtime/values.js");
const RT_VM_CORE_JS: &str = include_str!("../runtime/vm_core.js");
const RT_OPS_TEXT_JS: &str = include_str!("../runtime/ops_text.js");
const RT_OPS_COLLECTIONS_JS: &str = include_str!("../runtime/ops_collections.js");
const RT_OPS_SYS_JS: &str = include_str!("../runtime/ops_sys.js");
const RT_OPS_CONC_JS: &str = include_str!("../runtime/ops_conc.js");
const RT_FFI_JS: &str = include_str!("../runtime/ffi.js");
const RT_DEVTOOLS_JS: &str = include_str!("../runtime/devtools.js");
const RT_HOST_BROWSER_JS: &str = include_str!("../runtime/host_browser.js");
const RT_HOST_NODE_CORE_JS: &str = include_str!("../runtime/host_node_core.js");
const RT_HOST_NODE_OS_JS: &str = include_str!("../runtime/host_node_os.js");
const RT_HOST_NODE_NET_JS: &str = include_str!("../runtime/host_node_net.js");

/// Returns the ordered list of `(source, needs_section_slicing)` JS modules required for
/// `(target, features)`.
pub(crate) fn select_inlined_modules(
    target: CompileTarget,
    features: RuntimeFeatures,
) -> Vec<(&'static str, bool)> {
    let active = features.close_deps();
    let mut modules: Vec<(&'static str, bool)> = vec![(RT_VALUES_JS, true), (RT_VM_CORE_JS, true)];

    if active.intersects(RuntimeFeatures::STR_BYTES | RuntimeFeatures::MATH_FMT) {
        modules.push((RT_OPS_TEXT_JS, true));
    }
    if active.contains(RuntimeFeatures::COLLECTIONS) {
        modules.push((RT_OPS_COLLECTIONS_JS, false));
    }
    if active.intersects(
        RuntimeFeatures::ARENA
            | RuntimeFeatures::SYS_BUF
            | RuntimeFeatures::ATOMICS
            | RuntimeFeatures::PAR_SYNC
            | RuntimeFeatures::OS_HOST,
    ) {
        modules.push((RT_OPS_SYS_JS, true));
    }
    if active.contains(RuntimeFeatures::CONC) {
        modules.push((RT_OPS_CONC_JS, false));
    }
    if active.contains(RuntimeFeatures::FFI) {
        modules.push((RT_FFI_JS, false));
    }
    if active.contains(RuntimeFeatures::DEVTOOLS) {
        modules.push((RT_DEVTOOLS_JS, false));
    }

    if target == CompileTarget::JsBrowser {
        modules.push((RT_HOST_BROWSER_JS, true));
    } else {
        modules.push((RT_HOST_NODE_CORE_JS, true));
        if active.intersects(RuntimeFeatures::OS_HOST | RuntimeFeatures::CONC) {
            modules.push((RT_HOST_NODE_OS_JS, true));
        }
        if active.contains(RuntimeFeatures::NET) {
            modules.push((RT_HOST_NODE_NET_JS, false));
        }
    }

    modules
}

/// Flattens a single compiled JS ESM module by stripping `import`, `export { ... }`, `export *`,
/// `export {};`, `//# sourceMappingURL=`, and leading `export ` keywords, then slices `@ril-section`.
pub(crate) fn flatten_js_module(src: &str, features: RuntimeFeatures, slice: bool) -> String {
    let active = features.close_deps();
    let sliced = if slice {
        slice_runtime_sections(src, active, "//", "")
    } else {
        src.to_owned()
    };
    strip_esm_imports_exports(&sliced)
}

fn strip_esm_imports_exports(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut skipping_stmt = false;
    for line in src.lines() {
        let trimmed = line.trim();
        if skipping_stmt {
            if trimmed.ends_with(';') {
                skipping_stmt = false;
            }
            continue;
        }
        if trimmed.starts_with("import ")
            || trimmed.starts_with("export {")
            || trimmed.starts_with("export *")
        {
            if !trimmed.ends_with(';') {
                skipping_stmt = true;
            }
            continue;
        }
        if trimmed.starts_with("//# sourceMappingURL=") {
            continue;
        }
        if let Some(rest) = line.strip_prefix("export ") {
            out.push_str(rest);
        } else {
            out.push_str(line);
        }
        out.push('\n');
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strip_esm_handles_multiline_imports_and_reexports() {
        let src = "\
import {
  a,
  b,
} from \"./values.js\";
import \"./ops_text.js\";
export { a, b };
export {
  c,
} from \"./other.js\";
export * from \"./bar.js\";
export {};
export function keep(x) { return x; }
//# sourceMappingURL=test.js.map
";
        let stripped = strip_esm_imports_exports(src);
        assert_eq!(stripped, "function keep(x) { return x; }\n");
    }
}
