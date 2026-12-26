import assert from "node:assert/strict";
import { describe, it } from "node:test";
import {
  $ffiCall,
  $ffiEncode,
  $ffiMaterialize,
  type FfiSchema,
  transferBytes,
} from "../src/ffi.ts";
import { $mkHandle, $mkMap, $mkRec, $mkStr, type RilBytes } from "../src/values.ts";
import { $ops, createRuntime } from "../src/vm.ts";

describe("@ril/runtime FFI proxy soundness, transferBytes & TypedArray buffers", () => {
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

  it("transfers owned Uint8Array zero-copy via transferBytes and guards edge cases", () => {
    const rt = createRuntime();
    const owned = new Uint8Array([10, 20, 30, 40]);
    const token = transferBytes(owned);
    assert.equal(owned.buffer.detached, true, "full unshared buffer must detach on transfer");

    const mat1 = $ffiMaterialize(rt, token, { kind: "bytes" }, "$");
    assert.equal(mat1.ok, true);
    if (mat1.ok) {
      assert.deepEqual(Array.from((mat1.val as RilBytes).b), [10, 20, 30, 40]);
    }
    const mat2 = $ffiMaterialize(rt, token, { kind: "bytes" }, "$");
    assert.equal(mat2.ok, false);
    assert.throws(() => transferBytes(owned), TypeError);

    const slab = new Uint8Array([1, 2, 3, 4, 5, 6]);
    const sub = slab.subarray(2, 5);
    const subTok = transferBytes(sub);
    assert.equal(slab.buffer.detached, false, "subarray must not detach parent slab");
    const matSub = $ffiMaterialize(rt, subTok, { kind: "bytes" }, "$");
    assert.equal(matSub.ok, true);
    if (matSub.ok) {
      assert.deepEqual(Array.from((matSub.val as RilBytes).b), [3, 4, 5]);
    }

    const forged = $ffiMaterialize(rt, { __rilTransferredBytes: true }, { kind: "bytes" }, "$");
    assert.equal(forged.ok, false);
  });

  it("caches ^mut Map proxies in rt.sharedProxies and compares Ffi::Handles", () => {
    const rt = createRuntime();
    const m = $mkMap([[$mkStr("k"), 1n]]);
    const schema: FfiSchema = {
      kind: "map",
      valMode: "plain",
      key: { kind: "str" },
      val: { kind: "int", min: null, max: null, safeJsNumber: true },
    };
    const p1 = $ffiEncode(rt, m, schema, "shared", null, null, null);
    const p2 = $ffiEncode(rt, m, schema, "shared", null, null, null);
    assert.equal(p1, p2, "^mut Map proxy must preserve JS identity via rt.sharedProxies");

    const ref = { id: 1 };
    assert.equal($ops.ffiSameHandle(rt, $mkHandle(ref), $mkHandle(ref)), true);
    assert.equal($ops.ffiSameHandle(rt, $mkHandle(ref), $mkHandle({ id: 1 })), false);
  });
});
