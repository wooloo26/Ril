import assert from "node:assert/strict";
import { describe, it } from "node:test";
import { $mkArr, $mkRec, type RilValue } from "../src/values.ts";
import { $ops, createRuntime, UNWIND_OOM } from "../src/vm.ts";

describe("@ril/runtime arena, Sys::Buffer, atomics, par/sync & CSPRNG ops", () => {
  it("tracks fixed arena OOM and charges outer arena owners across inRegion", () => {
    const rt = createRuntime();
    const backing = $mkArr(new Array<RilValue>(64).fill(0n));
    const ftok = $ops.arenaFixedEnter(rt, backing);
    $ops.arenaRecordNew(rt, 0n, 2n);
    assert.equal(rt.unwindState, 0);
    $ops.arenaRecordNew(rt, 0n, 20n);
    assert.equal(rt.unwindState, UNWIND_OOM);
    assert.equal($ops.arenaTakeOom(rt), true);
    $ops.arenaScopeAbort(rt, ftok);

    const outer = $ops.sysArenaNew(rt, 256n);
    const tOuter = $ops.arenaScopeEnter(rt, outer);
    const outerArr = $ops.arenaArrayNew(rt, 0n, 8);
    const usedBefore = $ops.sysArenaUsed(rt, outer);

    const tInner = $ops.arenaScopedEnter(rt, 256n);
    const saved = $ops.arenaInRegionEnter(rt, 0n);
    $ops.arrayPush(rt, outerArr, 123n);
    assert.equal($ops.sysArenaUsed(rt, outer), usedBefore + 8n);
    $ops.arenaInRegionExit(rt, saved);

    $ops.arenaScopeAbort(rt, tInner);
    $ops.arenaScopeAbort(rt, tOuter);
    $ops.sysArenaFree(rt, outer);
  });

  it("supports Sys::Buffer scalar, f64, record views & CSPRNG fill", () => {
    const rt = createRuntime();
    const b1 = $ops.sysBufAlloc(rt, 4n, 7n, 1n, 0n);
    const b2 = $ops.sysBufAlloc(rt, 4n, 7n, 1n, 0n);
    assert.equal($ops.sysBufLen(rt, b1), 4n);
    assert.equal($ops.sysBufEqual(rt, b1, b2), true);
    $ops.sysBufSet(rt, b1, 1n, 42n);
    assert.equal($ops.sysBufGet(rt, b1, 1n), 42n);
    assert.equal($ops.sysBufEqual(rt, b1, b2), false);

    assert.equal($ops.sysBufResize(rt, b1, 6n, 99n), true);
    assert.equal($ops.sysBufLen(rt, b1), 6n);
    assert.equal($ops.sysBufGet(rt, b1, 5n), 99n);

    const rnd = $ops.sysBufAlloc(rt, 32n, 0n, 1n, 0n);
    assert.equal($ops.sysRandomFill(rt, rnd), 0n);
    let nonzero = 0;
    for (let i = 0n; i < 32n; i++) {
      if ($ops.sysBufGet(rt, rnd, i) !== 0n) nonzero++;
    }
    assert.ok(nonzero > 0);

    $ops.sysBufFree(rt, b1);
    $ops.sysBufFree(rt, b2);
    $ops.sysBufFree(rt, rnd);

    const rb = $ops.sysBufAlloc(rt, 2n, $mkRec(0, [11n, 22n]), 16n, 3n);
    assert.equal($ops.sysBufGetWord(rt, rb, 1n, 0n), 11n);
    $ops.sysBufSetWord(rt, rb, 0n, 1n, 77n);
    assert.equal($ops.sysBufGetWord(rt, rb, 0n, 1n), 77n);
    $ops.sysBufFree(rt, rb);
  });

  it("supports width-specialized atomics, mutex, channel & sharedCell", () => {
    const rt = createRuntime();
    const h8 = $ops.atomicAlloc(rt, 250n, 8);
    assert.equal($ops.atomicFetchAdd(rt, h8, 10n, 4n, 8), 250n);
    assert.equal($ops.atomicLoad(rt, h8, 4n, 8), 4n);
    const prev: RilValue[] = [0n];
    assert.equal($ops.atomicCas(rt, h8, 4n, 99n, 0x0404n, prev, 8), true);
    assert.equal(prev[0], 4n);
    $ops.atomicFree(rt, h8);

    const mu = $ops.mutexNew(rt, 10n, 0n);
    assert.equal($ops.mutexLock(rt, mu), 10n);
    $ops.mutexUnlock(rt, mu);
    $ops.mutexSet(rt, mu, 42n);
    const out: RilValue[] = [0n];
    assert.equal($ops.mutexTryLock(rt, mu, out), true);
    assert.equal(out[0], 42n);
    $ops.mutexUnlock(rt, mu);
    $ops.mutexFree(rt, mu);

    const ch = $ops.chanNew(rt, 2n, 0n);
    assert.equal($ops.chanSend(rt, ch, $mkArr([1n, 2n]), 1n), 0n);
    assert.equal($ops.chanSend(rt, ch, 99n, 1n), 0n);
    assert.equal($ops.chanSend(rt, ch, 100n, 1n), 1n);
    assert.equal($ops.chanRecv(rt, ch, out, 1n), 0n);
    $ops.chanCloseTx(rt, ch);
    $ops.chanCloseRx(rt, ch);

    const cell = $ops.sharedCellNew(rt, 1n);
    assert.equal($ops.sharedCellLoad(rt, cell), 1n);
    $ops.sharedCellStore(rt, cell, 2n);
    assert.equal($ops.sharedCellCas(rt, cell, 2n, 3n), true);
    assert.equal($ops.sharedCellLoad(rt, cell), 3n);
  });
});
