import assert from "node:assert/strict";
import { describe, it } from "node:test";
import {
  $clone,
  $cmp,
  $draftAbort,
  $draftBegin,
  $draftChild,
  $draftCommit,
  $draftRead,
  $eq,
  $intDiv,
  $intRem,
  $intShl,
  $intShr,
  $mkArr,
  $mkBytes,
  $mkMap,
  $mkRec,
  $mkStr,
  $UNIT,
  type RilArray,
  type RilRecord,
} from "../src/values.ts";
import { $ops, createRuntime } from "../src/vm.ts";

describe("@ril/runtime values, equality, cloning & CoW derive drafts", () => {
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

  it("aborts derive draft without mutating base snapshot", () => {
    const rt = createRuntime();
    const arr = $mkArr([1n, 2n]);
    const draft = $draftBegin(rt, arr);
    $ops.arraySet(rt, draft, 0n, 88n);
    assert.deepEqual(($draftRead(rt, draft) as RilArray).e, [88n, 2n]);
    $draftAbort(rt, draft);
    assert.deepEqual(arr.e, [1n, 2n]);
  });

  it("preserves significant bits and sign extension for large right shifts", () => {
    const runtime = createRuntime();
    let value = 2n;
    for (let step = 0; step < 16; step++) value = $intShl(runtime, value, 65536n);
    const count = 16n * 65536n;
    assert.equal($intShr(runtime, value, count), 2n);
    assert.equal($intShr(runtime, -value - 1n, count), -3n);
    assert.equal($intShr(runtime, value, count + 1n), 1n);
    assert.equal($intShr(runtime, value, count + 2n), 0n);
    assert.equal($intShr(runtime, -value, 1n << 100n), -1n);
  });

  it("validates truncating int div/rem, NaN ordering, structural equality & cyclic clone", () => {
    const rt = createRuntime();
    assert.equal($intDiv(rt, -7n, 2n), -3n);
    assert.equal($intRem(rt, -7n, 2n), -1n);
    assert.equal($eq(rt, $UNIT, $UNIT), true);
    assert.equal($eq(rt, Number.NaN, Number.NaN), false);
    assert.equal(Number.isNaN($cmp(rt, Number.NaN, 1.0)), true);
    assert.equal(Number.isNaN($cmp(rt, Number.NaN, Number.NaN)), true);
    assert.equal($cmp(rt, 1.0, 2.0), -1);
    assert.equal($cmp(rt, $mkStr("abc"), $mkStr("abd")), -1);
    assert.equal($eq(rt, $mkBytes(new Uint8Array([1, 2])), $mkBytes(new Uint8Array([1, 2]))), true);

    const m1 = $mkMap([
      [$mkStr("a"), 1n],
      [$mkStr("b"), 2n],
    ]);
    const m2 = $mkMap([
      [$mkStr("b"), 2n],
      [$mkStr("a"), 1n],
    ]);
    assert.equal($eq(rt, m1, m2), true);

    const cyc = $mkArr([1n]);
    cyc.e.push(cyc);
    const cloned = $clone(rt, cyc) as RilArray;
    assert.notEqual(cloned, cyc);
    assert.equal(cloned.e[0], 1n);
    assert.equal(cloned.e[1], cloned);
  });
});
