#!/usr/bin/env node
// @ril/compiler — TypeScript-like `rilc` CLI wrapper forwarding to the native `ril` compiler binary.

import { spawnSync } from "node:child_process";
import fs from "node:fs";
import { createRequire } from "node:module";
import path from "node:path";
import { fileURLToPath } from "node:url";

const require = createRequire(import.meta.url);
const __dirname: string = path.dirname(fileURLToPath(import.meta.url));

const KNOWN_SUBCOMMANDS: ReadonlySet<string> = new Set([
  "check",
  "build",
  "run",
  "test",
  "fmt",
  "lint",
  "fix",
  "inspect",
  "lsp",
  "emit-ir",
]);

export function resolveRilBinary(env: NodeJS.ProcessEnv = process.env): string {
  const override = env["RIL_BIN"];
  if (override && fs.existsSync(override)) {
    return override;
  }
  const platPkg = `@ril/compiler-${process.platform}-${process.arch}`;
  const exe = process.platform === "win32" ? "ril.exe" : "ril";
  try {
    const pkgJsonPath = require.resolve(`${platPkg}/package.json`);
    const candidate = path.join(path.dirname(pkgJsonPath), "bin", exe);
    if (fs.existsSync(candidate)) return candidate;
  } catch {
    // Platform optionalDependency not installed; fall back to local workspace / PATH.
  }
  // crates/lang-cgen-js/npm/packages/compiler/dist -> repo root is 6 levels up
  const repoRoot = path.resolve(__dirname, "..", "..", "..", "..", "..", "..");
  for (const profile of ["release", "debug"] as const) {
    const localBin = path.join(repoRoot, "target", profile, exe);
    if (fs.existsSync(localBin)) return localBin;
  }
  return exe;
}

export function translateArgs(argv: readonly string[]): string[] {
  const first = argv[0];
  if (first !== undefined && KNOWN_SUBCOMMANDS.has(first)) {
    return [...argv];
  }
  if (
    argv.includes("-h") ||
    argv.includes("--help") ||
    argv.includes("-V") ||
    argv.includes("--version")
  ) {
    return [...argv];
  }

  // TypeScript `tsc`-style default invocation:
  // `rilc [entry] [--target js/node|js/browser] [--outDir dist] [--watch] [--noEmit]`
  const out: string[] = ["build"];
  let hasPath = false;
  let hasTarget = false;
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i]!;
    if (arg === "--noEmit" || arg === "--no-emit") {
      out.push("--no-emit");
    } else if (arg === "--watch" || arg === "-w") {
      out.push("--watch");
    } else if (arg === "--outDir" || arg === "--out-dir") {
      out.push("--out-dir");
      const next = argv[i + 1];
      if (next !== undefined) {
        out.push(next);
        i++;
      }
    } else if (arg === "--target" || arg === "-t") {
      hasTarget = true;
      out.push("--target");
      const next = argv[i + 1];
      if (next !== undefined) {
        out.push(next);
        i++;
      }
    } else if (arg === "--inlineRuntime" || arg === "--inline-runtime") {
      out.push("--inline-runtime");
    } else if (arg === "--noSourceMap" || arg === "--no-source-map") {
      out.push("--no-source-map");
    } else if (arg === "--noEmitDts" || arg === "--no-emit-dts") {
      out.push("--no-emit-dts");
    } else if (!arg.startsWith("-") && !hasPath) {
      hasPath = true;
      out.push(arg);
    } else {
      out.push(arg);
    }
  }
  if (!hasPath) {
    out.splice(1, 0, ".");
  }
  if (!hasTarget) {
    out.push("--target", "js/node");
  }
  return out;
}

const isMain =
  process.argv[1] !== undefined && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url);

if (isMain) {
  const bin = resolveRilBinary();
  const forwarded = translateArgs(process.argv.slice(2));
  const res = spawnSync(bin, forwarded, { stdio: "inherit" });
  if (res.error) {
    console.error(`rilc: failed to execute '${bin}': ${res.error.message}`);
    process.exit(1);
  }
  process.exit(res.status ?? 1);
}
