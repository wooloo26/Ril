import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const EMBEDDED_FILES = [
  "values.js",
  "vm.js",
  "ffi.js",
  "devtools.js",
  "host_node.js",
  "host_browser.js",
];

const scriptDir = path.dirname(fileURLToPath(import.meta.url));
const runtimeDir = path.resolve(scriptDir, "..");
const distDir = path.join(runtimeDir, "dist");
const embeddedDir = path.resolve(runtimeDir, "..", "..", "..", "embedded");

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
  if (["values.js", "vm.js", "host_node.js", "host_browser.js"].includes(name) && sections === 0) {
    throw new Error(`${name}: expected @ril-section markers to survive TypeScript emit`);
  }
}

const checkOnly = process.argv.includes("--check");
if (!checkOnly) {
  mkdirSync(embeddedDir, { recursive: true });
}

const drifted = [];
for (const name of EMBEDDED_FILES) {
  const srcPath = path.join(distDir, name);
  const dstPath = path.join(embeddedDir, name);
  const expected = normalize(readFileSync(srcPath, "utf8"));
  validateSectionMarkers(name, expected);
  if (checkOnly) {
    let actual = null;
    try {
      actual = readFileSync(dstPath, "utf8");
    } catch {
      actual = null;
    }
    if (actual !== expected) {
      drifted.push(name);
    }
  } else {
    writeFileSync(dstPath, expected, "utf8");
  }
}

if (checkOnly && drifted.length > 0) {
  console.error(
    `Embedded JS runtime out of sync with dist/: ${drifted.join(", ")}. Run pnpm run build in crates/lang-cgen-js/npm.`,
  );
  process.exit(1);
}
