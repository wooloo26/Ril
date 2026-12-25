import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { describe, it } from "node:test";
import { fileURLToPath } from "node:url";
import {
  $ffiCall,
  $ffiEncode,
  $ffiMaterialize,
  $wrapRilExport,
  type FfiSchema,
  transferBytes,
} from "../src/ffi.ts";
import {
  $draftBegin,
  $draftChild,
  $draftCommit,
  $eq,
  $mkArr,
  $mkMap,
  $mkRec,
  $mkStr,
  $UNIT,
  type RilBytes,
  type RilGeneratorFn,
  type RilRecord,
  type RilValue,
} from "../src/values.ts";
import {
  $ops,
  cancelFiber,
  createFiber,
  createRuntime,
  OP_AWAIT,
  OP_FOREIGN,
  runAsync,
  runSync,
} from "../src/vm.ts";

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

  it("isolates concurrent async fibers and sync re-entrancy without corrupting stacks or unwind state", async () => {
    const rt = createRuntime();
    let resolveA!: (v: RilValue) => void;
    let resolveB!: (v: RilValue) => void;
    const pA = new Promise<RilValue>((r) => {
      resolveA = r;
    });
    const pB = new Promise<RilValue>((r) => {
      resolveB = r;
    });

    const asyncA: RilGeneratorFn = function* (_rt, _env) {
      const inp = yield { op: OP_AWAIT, promise: pA };
      return ((inp.v as bigint) ?? 0n) + 10n;
    };
    const asyncB: RilGeneratorFn = function* (r, _env) {
      const inp = yield { op: OP_AWAIT, promise: pB };
      if (inp.v === 0n) {
        r.raise("fiber B boom");
        return $UNIT;
      }
      return (inp.v as bigint) + 20n;
    };
    const syncC: RilGeneratorFn = function* (_rt, _env, x: RilValue) {
      if ((x as bigint) < 0n) yield { op: OP_AWAIT, promise: pA };
      return (x as bigint) * 3n;
    };

    const expA = $wrapRilExport(rt, asyncA, {
      name: "asyncA",
      isAsync: true,
      params: [],
      result: { kind: "int", min: null, max: null, safeJsNumber: true },
    });
    const expB = $wrapRilExport(rt, asyncB, {
      name: "asyncB",
      isAsync: true,
      params: [],
      result: { kind: "int", min: null, max: null, safeJsNumber: true },
    });

    const futA = expA() as Promise<number>;
    const futB = expB() as Promise<number>;

    // Run a synchronous fiber while both async fibers are suspended.
    assert.equal(runSync(rt, syncC, $UNIT, [7n]), 21n);

    // Panic in fiber B must reject B's Promise WITHOUT poisoning fiber A!
    resolveB(0n);
    await assert.rejects(futB, /Ril panic in 'asyncB': fiber B boom/);

    resolveA(5n);
    assert.equal(await futA, 15);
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
    // Single-use token: second use must fail.
    const mat2 = $ffiMaterialize(rt, token, { kind: "bytes" }, "$");
    assert.equal(mat2.ok, false);

    // Already detached buffer must throw TypeError.
    assert.throws(() => transferBytes(owned), TypeError);

    // Subarray / Node pooled Buffer must copy safely without detaching the underlying slab.
    const slab = new Uint8Array([1, 2, 3, 4, 5, 6]);
    const sub = slab.subarray(2, 5);
    const subTok = transferBytes(sub);
    assert.equal(slab.buffer.detached, false, "subarray must not detach parent slab");
    const matSub = $ffiMaterialize(rt, subTok, { kind: "bytes" }, "$");
    assert.equal(matSub.ok, true);
    if (matSub.ok) {
      assert.deepEqual(Array.from((matSub.val as RilBytes).b), [3, 4, 5]);
    }

    // Forged token must be rejected.
    const forged = $ffiMaterialize(rt, { __rilTransferredBytes: true }, { kind: "bytes" }, "$");
    assert.equal(forged.ok, false);
  });

  it("caches ^mut Map proxies in rt.sharedProxies for identity preservation", () => {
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
  });

  it("cancels a suspended async fiber via cancelFiber, invoking AwaitSignal.cancel and LIFO defer unwind", async () => {
    const rt = createRuntime();
    const events: string[] = [];
    let hostCancelled = false;
    const fn: RilGeneratorFn = function* () {
      const res = (yield {
        op: OP_FOREIGN,
        invoke: () => ({
          $rilAwait: true as const,
          promise: new Promise<void>(() => {
            // Never resolves unless cancelled.
          }),
          cancel: () => {
            hostCancelled = true;
            events.push("host_cancel");
          },
        }),
        args: [],
        cleanup: false,
      }) as { u: boolean; v: RilValue };
      if (res.u) {
        events.push("defer_unwind");
        return $UNIT;
      }
      events.push("normal_end");
      return $UNIT;
    };
    const fiber = createFiber();
    const done = runAsync(rt, fn, $UNIT, [], fiber);
    assert.equal(hostCancelled, false);
    cancelFiber(rt, fiber);
    await done;
    assert.equal(hostCancelled, true);
    assert.deepEqual(events, ["host_cancel", "defer_unwind"]);
  });

  it("keeps Rust embedded runtime modules synced with compiled dist/", () => {
    const testDir = path.dirname(fileURLToPath(import.meta.url));
    const runtimeDir = path.resolve(testDir, "..");
    const distDir = path.join(runtimeDir, "dist");
    if (!existsSync(distDir)) return;
    const embeddedDir = path.resolve(runtimeDir, "..", "..", "..", "embedded");
    const files = [
      "values.js",
      "vm.js",
      "ffi.js",
      "devtools.js",
      "host_node.js",
      "host_browser.js",
    ];
    for (const file of files) {
      const distPath = path.join(distDir, file);
      if (!existsSync(distPath)) continue;
      const body = readFileSync(distPath, "utf8")
        .replace(/\r\n/g, "\n")
        .replace(/\n?\/\/# sourceMappingURL=[^\n]*\n?$/u, "")
        .trimEnd();
      const expected = `${body}\n`;
      const actual = readFileSync(path.join(embeddedDir, file), "utf8");
      assert.equal(actual, expected, `embedded/${file} is out of sync with runtime/dist/${file}`);
    }
  });
});
