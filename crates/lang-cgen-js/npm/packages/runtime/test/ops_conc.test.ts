import assert from "node:assert/strict";
import { describe, it } from "node:test";
import { $mkClo, $UNIT, type RilGeneratorFn, type RilValue } from "../src/values.ts";
import { $ops, createRuntime, OP_FOREIGN, runAsync } from "../src/vm.ts";

describe("@ril/runtime structured concurrency, sim scheduler, channels & watch", () => {
  it("runs deterministic Conc::sim clock, scope spawn/join, race, MPSC channel & watch", async () => {
    const rt = createRuntime();

    const simMain: RilGeneratorFn = function* (r) {
      const prev = $ops.concSimEnter(r as any, 42n, 1000n);
      const sid = $ops.concScopeEnter(r as any);

      const slowTask: RilGeneratorFn = function* (rr) {
        yield { op: OP_FOREIGN, invoke: $ops.concSleepMs, args: [50n], cleanup: false };
        return $ops.concClockMs(rr as any);
      };
      const fastTask: RilGeneratorFn = function* () {
        yield { op: OP_FOREIGN, invoke: $ops.concSleepMs, args: [10n], cleanup: false };
        return 77n;
      };

      const tid = $ops.concSpawn(r as any, sid, $mkClo(slowTask, $UNIT));
      const joined = yield { op: OP_FOREIGN, invoke: $ops.concJoin, args: [tid], cleanup: false };
      assert.equal(joined.v, 1050n);

      const slot: RilValue[] = [$UNIT];
      const winner = yield {
        op: OP_FOREIGN,
        invoke: $ops.concRace,
        args: [$mkClo(slowTask, $UNIT), $mkClo(fastTask, $UNIT), slot],
        cleanup: false,
      };
      assert.equal(winner.v, 1n);
      assert.equal(slot[0], 77n);

      // Async MPSC channel
      const ch = $ops.concChanNew(r as any, 1n);
      const producer: RilGeneratorFn = function* (rr) {
        yield { op: OP_FOREIGN, invoke: $ops.concChanSend, args: [ch, 11n, 0n], cleanup: false };
        yield { op: OP_FOREIGN, invoke: $ops.concChanSend, args: [ch, 22n, 0n], cleanup: false };
        $ops.concChanCloseTx(rr as any, ch);
        return $UNIT;
      };
      const ptid = $ops.concSpawn(r as any, sid, $mkClo(producer, $UNIT));
      const outBuf: RilValue[] = [$UNIT];
      const r1 = yield {
        op: OP_FOREIGN,
        invoke: $ops.concChanRecv,
        args: [ch, outBuf, 0n],
        cleanup: false,
      };
      const v1 = outBuf[0];
      const r2 = yield {
        op: OP_FOREIGN,
        invoke: $ops.concChanRecv,
        args: [ch, outBuf, 0n],
        cleanup: false,
      };
      const v2 = outBuf[0];
      yield { op: OP_FOREIGN, invoke: $ops.concJoin, args: [ptid], cleanup: false };
      $ops.concChanCloseRx(r as any, ch);
      assert.deepEqual([r1.v, v1, r2.v, v2], [0n, 11n, 0n, 22n]);

      // Watch latest-value slot
      const w = $ops.concWatchNew(r as any, 1n);
      const wslot: RilValue[] = [$UNIT];
      const ver0 = $ops.concWatchLatest(r as any, w, wslot);
      assert.equal(wslot[0], 1n);
      $ops.concWatchSend(r as any, w, 2n);
      $ops.concWatchSend(r as any, w, 3n);
      const ver1 = yield {
        op: OP_FOREIGN,
        invoke: $ops.concWatchChanged,
        args: [w, ver0, wslot],
        cleanup: false,
      };
      assert.ok((ver1.v as bigint) > ver0);
      assert.equal(wslot[0], 3n);
      $ops.concWatchClose(r as any, w);

      yield { op: OP_FOREIGN, invoke: $ops.concScopeExit, args: [sid], cleanup: false };
      $ops.concSimExit(r as any, prev);
      return 42n;
    };

    assert.equal(await runAsync(rt, simMain, $UNIT, []), 42n);
  });
});
