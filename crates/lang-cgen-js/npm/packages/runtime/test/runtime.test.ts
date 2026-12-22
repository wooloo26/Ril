import assert from "node:assert/strict";
import { describe, it } from "node:test";
import { $ffiCall, $ffiMaterialize, type FfiSchema } from "../src/ffi.ts";
import {
  $draftBegin,
  $draftChild,
  $draftCommit,
  $eq,
  $mkArr,
  $mkRec,
  $mkStr,
  $UNIT,
  type RilRecord,
} from "../src/values.ts";
import { $ops, createRuntime } from "../src/vm.ts";

describe("@ril/runtime core & FFI proxy soundness", () => {
  it("isolates diamond siblings under edge-independent CoW derive drafts", () => {
    const rt = createRuntime({
      recordShapes: [
        [["x", false]],
        [
          ["a", false],
          ["b", false],
        ],
      ],
    });
    const leaf = $mkRec(0, [10n]);
    const root = $mkRec(1, [leaf, leaf]);
    const draft = $draftBegin(rt, root);
    const aDraft = $draftChild(rt, draft, 0, leaf) as RilRecord;
    aDraft.f[0] = 99n;
    const committed = $draftCommit(rt, draft) as RilRecord;

    assert.equal(leaf.f[0], 10n);
    assert.equal((committed.f[0] as RilRecord).f[0], 99n);
    assert.equal((committed.f[1] as RilRecord).f[0], 10n);
  });

  it("rejects cyclic objects for acyclic immutable ADTs", () => {
    const rt = createRuntime();
    const schema: FfiSchema = {
      kind: "record",
      shapeId: 0,
      name: "Node",
      acyclic: true,
      fields: [],
    };
    const cyclic: Record<string, unknown> = {};
    cyclic["self"] = cyclic;
    const recSchema: FfiSchema = {
      kind: "record",
      shapeId: 0,
      name: "Node",
      acyclic: true,
      fields: [{ name: "self", slotVar: false, mode: "plain", schema }],
    };
    const res = $ffiMaterialize(rt, cyclic, recSchema, "$");
    assert.equal(res.ok, false);
    if (!res.ok) {
      assert.match(res.actual, /cyclic/);
    }
  });

  it("rolls back mut proxy edits atomically on host throw and revokes on exit", () => {
    const rt = createRuntime({
      tagNames: ["None", "Some", "Ok", "Err", "Set"],
      recordShapes: [[["score", false]]],
    });
    const cfg = $mkRec(0, [42n]);
    const cfgSchema: FfiSchema = {
      kind: "record",
      shapeId: 0,
      name: "Config",
      acyclic: false,
      fields: [
        {
          name: "score",
          slotVar: true,
          mode: "plain",
          schema: { kind: "int", min: 0n, max: 100n, safeJsNumber: true },
        },
      ],
    };

    let leaked: Record<string, unknown> | null = null;
    const res = $ffiCall(
      rt,
      {
        rilName: "mut_throw",
        symbol: "mut_throw",
        isAsync: false,
        returnsFfiError: true,
        retainsShared: false,
        params: [{ name: "cfg", mode: "mut", schema: cfgSchema }],
        result: {
          kind: "result",
          isFfiError: true,
          ok: { kind: "unit" },
          err: { kind: "any" },
        },
      },
      (c: Record<string, unknown>) => {
        leaked = c;
        c["score"] = 88;
        throw new RangeError("boom");
      },
      [cfg],
    );

    assert.equal(cfg.f[0], 42n, "mut edit must roll back on throw");
    assert.equal($ops.isTagId(rt, res as any, 3n), true, "returns Err(HostThrow)");
    assert.throws(() => {
      void leaked?.["score"];
    }, TypeError);
  });

  it("validates Unicode scalar length and bytesFromArray Option return", () => {
    const rt = createRuntime();
    assert.equal($ops.len(rt, $mkStr("😀a")), 2n);
    const valid = $ops.bytesFromArray(rt, $mkArr([65n, 66n]));
    assert.equal($ops.isTagId(rt, valid, 1n), true);
    const invalid = $ops.bytesFromArray(rt, $mkArr([256n]));
    assert.equal($ops.isTagId(rt, invalid, 0n), true);
    assert.equal($eq(rt, $UNIT, $UNIT), true);
  });
});
