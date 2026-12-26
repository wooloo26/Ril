import assert from "node:assert/strict";
import { describe, it } from "node:test";
import { $wrapRilExport } from "../src/ffi.ts";
import {
  $mkArr,
  $mkClo,
  $mkStr,
  $UNIT,
  type RilGeneratorFn,
  type RilStr,
  type RilValue,
} from "../src/values.ts";
import {
  $ops,
  cancelFiber,
  createFiber,
  createRuntime,
  OP_ABORT_CTL,
  OP_AWAIT,
  OP_CALL_FN_HANDLER,
  OP_FOREIGN,
  OP_PERFORM_CTL,
  OP_RESUME_CTL,
  OP_WITH_CTL,
  RilAbortError,
  runAsync,
  runSync,
  UNWIND_NONE,
} from "../src/vm.ts";

describe("@ril/runtime VM trampoline, ctl effects & fiber isolation", () => {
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

    assert.equal(runSync(rt, syncC, $UNIT, [7n]), 21n);

    resolveB(0n);
    await assert.rejects(futB, /Ril panic in 'asyncB': fiber B boom/);

    resolveA(5n);
    assert.equal(await futA, 15);
  });

  it("dispatches fn handlers, one-shot ctl resume/unwind, panic recovery & double-panic abort", () => {
    const rt = createRuntime();
    const events: string[] = [];

    const fnHandler: RilGeneratorFn = function* (_r, _env, x: RilValue) {
      yield* [];
      return (x as bigint) * 5n;
    };
    const fnCaller: RilGeneratorFn = function* (r, _env) {
      $ops.handlerPushFn(r as any, 7n, $mkClo(fnHandler, $UNIT));
      const res = yield { op: OP_CALL_FN_HANDLER, opId: 7, args: [6n], cleanup: false };
      $ops.handlerPop(r as any);
      return res.v;
    };
    assert.equal(runSync(rt, fnCaller, $UNIT, []), 30n);

    const ctlHandler: RilGeneratorFn = function* (_r, _env, v: RilValue, k: RilValue) {
      events.push(`handle:${String(v)}`);
      if (v === 1n) {
        const res = yield { op: OP_RESUME_CTL, k, val: 100n, cleanup: false };
        return res.v;
      }
      yield { op: OP_ABORT_CTL, k, cleanup: false };
      return 777n;
    };
    const body: RilGeneratorFn = function* () {
      const a = yield { op: OP_PERFORM_CTL, opId: 42, args: [1n], packed: true, cleanup: false };
      const b = yield { op: OP_PERFORM_CTL, opId: 42, args: [2n], packed: true, cleanup: false };
      if (b.u) {
        events.push("defer_cleanup");
        return $UNIT;
      }
      return (a.v as bigint) + (b.v as bigint);
    };
    const root: RilGeneratorFn = function* () {
      const res = yield {
        op: OP_WITH_CTL,
        entries: $mkArr([42n, 1n, $mkClo(ctlHandler, $UNIT)]),
        body: $mkClo(body, $UNIT),
        cleanup: false,
      };
      return res.v;
    };
    assert.equal(runSync(rt, root, $UNIT, []), 777n);
    assert.deepEqual(events, ["handle:1", "handle:2", "defer_cleanup"]);

    $ops.panic(rt, $mkStr("recoverable"));
    const taken = $ops.panicTake(rt) as RilStr;
    assert.equal(taken.s, "recoverable");
    assert.equal(rt.unwindState, UNWIND_NONE);

    rt.raise("first");
    rt.enterCleanup();
    assert.throws(() => rt.raise("second"), RilAbortError);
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
});
