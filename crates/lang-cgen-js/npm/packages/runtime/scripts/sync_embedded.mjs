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

const checkOnly = process.argv.includes("--check");
if (!checkOnly) {
  mkdirSync(embeddedDir, { recursive: true });
}

const drifted = [];
for (const name of EMBEDDED_FILES) {
  const srcPath = path.join(distDir, name);
  const dstPath = path.join(embeddedDir, name);
  const expected = normalize(readFileSync(srcPath, "utf8"));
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
