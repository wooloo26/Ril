import { mkdirSync, readdirSync, readFileSync, unlinkSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const RUNTIME_MODULES = [
  "values.js",
  "vm_core.js",
  "ops_text.js",
  "ops_collections.js",
  "ops_sys.js",
  "ops_conc.js",
  "ffi.js",
  "devtools.js",
  "host_browser.js",
  "host_node_core.js",
  "host_node_os.js",
  "host_node_net.js",
];

const SECTIONED_MODULES = new Set([
  "values.js",
  "vm_core.js",
  "ops_text.js",
  "ops_sys.js",
  "host_browser.js",
  "host_node_core.js",
  "host_node_os.js",
]);

const scriptDir = path.dirname(fileURLToPath(import.meta.url));
const runtimePkgDir = path.resolve(scriptDir, "..");
const distDir = path.join(runtimePkgDir, "dist");
const outRuntimeDir = path.resolve(runtimePkgDir, "..", "..", "..", "runtime");

function normalize(source) {
  const body = source
    .replace(/\r\n/g, "\n")
    .replace(/\n?\/\/# sourceMappingURL=[^\n]*\n?$/u, "")
    .trimEnd();
  return `${body}\n`;
}

function validateSectionMarkers(name, source) {
  let depth = 0;
  let sections = 0;
  const lines = source.split("\n");
  for (let i = 0; i < lines.length; i++) {
    const trimmed = lines[i].trim();
    if (!trimmed.startsWith("//")) continue;
    const inner = trimmed.slice(2).trim();
    if (inner.startsWith("@ril-section:")) {
      const expr = inner.slice("@ril-section:".length).trim();
      if (!expr) {
        throw new Error(`${name}:${i + 1}: empty @ril-section expression`);
      }
      depth++;
      sections++;
    } else if (inner === "@ril-end-section") {
      if (depth === 0) {
        throw new Error(`${name}:${i + 1}: unmatched @ril-end-section`);
      }
      depth--;
    }
  }
  if (depth !== 0) {
    throw new Error(`${name}: ${depth} unclosed @ril-section marker(s) at EOF`);
  }
  if (SECTIONED_MODULES.has(name) && sections === 0) {
    throw new Error(`${name}: expected @ril-section markers to survive TypeScript emit`);
  }
}

const checkOnly = process.argv.includes("--check");
if (!checkOnly) {
  mkdirSync(outRuntimeDir, { recursive: true });
}

const expectedSet = new Set(RUNTIME_MODULES);
const drifted = [];
for (const name of RUNTIME_MODULES) {
  const srcPath = path.join(distDir, name);
  const dstPath = path.join(outRuntimeDir, name);
  const expected = normalize(readFileSync(srcPath, "utf8"));
  validateSectionMarkers(name, expected);
  let actual = null;
  try {
    actual = readFileSync(dstPath, "utf8");
  } catch {
    actual = null;
  }
  if (actual !== expected) {
    if (checkOnly) {
      drifted.push(name);
    } else {
      writeFileSync(dstPath, expected, "utf8");
    }
  }
}

const stale = [];
try {
  for (const entry of readdirSync(outRuntimeDir)) {
    if (entry.endsWith(".js") && !expectedSet.has(entry)) {
      if (checkOnly) {
        stale.push(entry);
      } else {
        unlinkSync(path.join(outRuntimeDir, entry));
      }
    }
  }
} catch {
  if (checkOnly) {
    drifted.push("<missing runtime/ dir>");
  }
}

if (checkOnly && (drifted.length > 0 || stale.length > 0)) {
  if (drifted.length > 0) {
    console.error(
      `JS runtime out of sync with dist/: ${drifted.join(", ")}. Run pnpm run build in crates/lang-cgen-js/npm.`,
    );
  }
  if (stale.length > 0) {
    console.error(`Stale JS runtime file(s) in crates/lang-cgen-js/runtime/: ${stale.join(", ")}.`);
  }
  process.exit(1);
}
