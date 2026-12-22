import assert from "node:assert/strict";
import { describe, it } from "node:test";
import { translateArgs } from "../src/rilc.ts";

describe("@ril/compiler rilc CLI translation", () => {
  it("translates tsc-style flags into ril build flags", () => {
    assert.deepEqual(translateArgs(["--watch", "--outDir", "dist", "--noEmit"]), [
      "build",
      ".",
      "--watch",
      "--out-dir",
      "dist",
      "--no-emit",
      "--target",
      "js/node",
    ]);
  });

  it("respects explicit entry path and browser target", () => {
    assert.deepEqual(translateArgs(["src/app.ril", "--target", "js/browser", "--inlineRuntime"]), [
      "build",
      "src/app.ril",
      "--target",
      "js/browser",
      "--inline-runtime",
    ]);
  });

  it("passes through native ril subcommands verbatim", () => {
    assert.deepEqual(translateArgs(["check", "--target", "js/browser", "src/app.ril"]), [
      "check",
      "--target",
      "js/browser",
      "src/app.ril",
    ]);
  });
});
