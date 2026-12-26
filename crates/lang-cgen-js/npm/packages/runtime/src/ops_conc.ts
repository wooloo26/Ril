// @ril/runtime/ops_conc — Structured fiber concurrency, deterministic sim scheduler, channels & watch.

import {
  $clone,
  $isRilObj,
  $UNIT,
  $unwrapDraft,
  K_ARR,
  type RilClosure,
  type RilValue,
} from "./values.ts";
import {
  type AwaitSignal,
  cancelFiber,
  cloneFiberHandlers,
  createFiber,
  type RilFiber,
  type RilRuntime,
  registerConcHooks,
  registerOps,
  runAsync,
  UNWIND_PANIC,
} from "./vm_core.ts";

interface JsConcTimer {
  readonly wakeMs: bigint;
  readonly seq: number;
  readonly fiber: RilFiber;
  readonly resolve: () => void;
  cancelled: boolean;
}

interface JsConcYield {
  readonly fiber: RilFiber;
  readonly resolve: () => void;
  cancelled: boolean;
}

interface JsSimWaiter {
  readonly fiber: RilFiber;
  readonly reject: (err: Error) => void;
}

interface JsSimContext {
  rng: bigint;
  nowMs: bigint;
  activeRunnable: number;
  readonly timers: JsConcTimer[];
  readonly yields: JsConcYield[];
  readonly waiters: Map<RilFiber, (err: Error) => void>;
  pumpScheduled: boolean;
  seq: number;
}

interface JsConcTask {
  readonly fiber: RilFiber;
  readonly promise: Promise<RilValue>;
  readonly waiters: JsSimWaiter[];
  done: boolean;
  value: RilValue;
  panic: string | null;
}

interface JsConcMode {
  readonly kind: "idle" | "sim" | "host";
  readonly simCtx: JsSimContext | null;
}

interface JsConcChanWaiter {
  readonly fiber: RilFiber;
  readonly resolve: () => void;
  readonly reject: (err: Error) => void;
  cancelled: boolean;
}

interface JsConcChan {
  readonly cap: number;
  readonly buf: [RilValue, boolean][];
  txClosed: boolean;
  rxClosed: boolean;
  readonly sendWaiters: JsConcChanWaiter[];
  readonly recvWaiters: JsConcChanWaiter[];
}

interface JsConcWatch {
  val: RilValue;
  version: bigint;
  closed: boolean;
  readonly waiters: JsConcChanWaiter[];
}

interface JsConcState {
  mode: JsConcMode;
  readonly savedModes: JsConcMode[];
  readonly scopes: Map<number, number[]>;
  readonly tasks: Map<number, JsConcTask>;
  readonly chans: Map<number, JsConcChan>;
  readonly watches: Map<number, JsConcWatch>;
  nextId: number;
}

const CONC_STATES: WeakMap<RilRuntime, JsConcState> = new WeakMap();

function getConcState(rt: RilRuntime): JsConcState {
  let st = CONC_STATES.get(rt);
  if (!st) {
    st = createConcState();
    CONC_STATES.set(rt, st);
  }
  return st;
}

function fiberSimCtx(fiber: RilFiber): JsSimContext | null {
  return fiber.simCtx as JsSimContext | null;
}

function createChildFiber(rt: RilRuntime): RilFiber {
  const child = createFiber();
  child.simCtx = getConcState(rt).mode.simCtx;
  cloneFiberHandlers(rt, child);
  return child;
}

function createConcState(): JsConcState {
  return {
    mode: { kind: "idle", simCtx: null },
    savedModes: [],
    scopes: new Map(),
    tasks: new Map(),
    chans: new Map(),
    watches: new Map(),
    nextId: 1,
  };
}

function wakeOneConcWaiter(list: JsConcChanWaiter[]): void {
  while (list.length > 0) {
    const w = list.shift()!;
    if (w.cancelled || w.fiber.cancelled) continue;
    const sctx = fiberSimCtx(w.fiber);
    if (sctx) sctx.waiters.delete(w.fiber);
    simMarkRunnable(w.fiber, sctx);
    w.resolve();
    return;
  }
}

function wakeAllConcWaiters(list: JsConcChanWaiter[]): void {
  const pending = list.splice(0);
  for (const w of pending) {
    if (w.cancelled || w.fiber.cancelled) continue;
    const sctx = fiberSimCtx(w.fiber);
    if (sctx) sctx.waiters.delete(w.fiber);
    simMarkRunnable(w.fiber, sctx);
    w.resolve();
  }
}

function concNextRand(ctx: JsSimContext): bigint {
  let x = ctx.rng === 0n ? 0x9e3779b97f4a7c15n : ctx.rng;
  x ^= x >> 12n;
  x ^= BigInt.asUintN(64, x << 25n);
  x ^= x >> 27n;
  ctx.rng = BigInt.asUintN(64, x);
  return BigInt.asUintN(64, x * 0x2545f4914f6cdd1dn);
}

function simMarkRunnable(fiber: RilFiber, ctx: JsSimContext | null): void {
  if (!ctx) return;
  if (fiber.simCtx !== ctx) {
    if (fiber.simCtx && fiber.simRunnable) {
      simMarkParkedOrDone(fiber);
    }
    fiber.simCtx = ctx;
  }
  if (!fiber.simRunnable) {
    fiber.simRunnable = true;
    ctx.activeRunnable++;
  }
}

function simMarkParkedOrDone(fiber: RilFiber): void {
  const ctx = fiber.simCtx as JsSimContext | null;
  if (!ctx) return;
  if (fiber.simRunnable) {
    fiber.simRunnable = false;
    ctx.activeRunnable = Math.max(0, ctx.activeRunnable - 1);
  }
  if (ctx.activeRunnable === 0) {
    scheduleSimPump(ctx);
  }
}

function scheduleSimPump(ctx: JsSimContext): void {
  if (ctx.pumpScheduled) return;
  ctx.pumpScheduled = true;
  Promise.resolve().then(() => {
    ctx.pumpScheduled = false;
    if (ctx.activeRunnable > 0) return;

    // Scrub cancelled yields and wake one deterministically via PRNG.
    const liveYields = ctx.yields.filter((y) => !y.cancelled && !y.fiber.cancelled);
    ctx.yields.length = 0;
    ctx.yields.push(...liveYields);
    if (ctx.yields.length > 0) {
      const idx = ctx.yields.length > 1 ? Number(concNextRand(ctx) % BigInt(ctx.yields.length)) : 0;
      const picked = ctx.yields.splice(idx, 1)[0]!;
      simMarkRunnable(picked.fiber, ctx);
      picked.resolve();
      return;
    }

    // All runnable fibers and yields are exhausted: advance virtual clock to earliest live timer.
    const liveTimers = ctx.timers.filter((t) => !t.cancelled && !t.fiber.cancelled);
    ctx.timers.length = 0;
    ctx.timers.push(...liveTimers);
    if (ctx.timers.length > 0) {
      let bestIdx = 0;
      for (let i = 1; i < ctx.timers.length; i++) {
        const cur = ctx.timers[i]!;
        const best = ctx.timers[bestIdx]!;
        if (cur.wakeMs < best.wakeMs || (cur.wakeMs === best.wakeMs && cur.seq < best.seq)) {
          bestIdx = i;
        }
      }
      const next = ctx.timers.splice(bestIdx, 1)[0]!;
      if (next.wakeMs > ctx.nowMs) ctx.nowMs = next.wakeMs;
      simMarkRunnable(next.fiber, ctx);
      next.resolve();
      return;
    }

    // No runnable fibers, no yields, no timers, yet waiters remain parked -> deterministic deadlock.
    if (ctx.waiters.size > 0) {
      const err = new Error(
        "Conc::sim deadlock: all fibers parked with no runnable tasks or pending timers",
      );
      const pending = Array.from(ctx.waiters.entries());
      ctx.waiters.clear();
      for (const [waiterFiber, reject] of pending) {
        simMarkRunnable(waiterFiber, ctx);
        reject(err);
      }
    }
  });
}

registerConcHooks({
  onFiberCancel(fiber: RilFiber): void {
    const simCtx = fiber.simCtx as JsSimContext | null;
    if (simCtx) simCtx.waiters.delete(fiber);
  },
  onFiberRunnable(fiber: RilFiber): void {
    simMarkRunnable(fiber, fiber.simCtx as JsSimContext | null);
  },
  onFiberParkedOrDone(fiber: RilFiber): void {
    simMarkParkedOrDone(fiber);
  },
});

registerOps({
  concSimEnter(rt: RilRuntime, seed: RilValue, startMs: RilValue): bigint {
    const prev = getConcState(rt).mode;
    const idx = getConcState(rt).savedModes.length;
    getConcState(rt).savedModes.push(prev);
    const s = BigInt(seed as bigint | number);
    const simCtx: JsSimContext = {
      rng: s === 0n ? 1n : BigInt.asUintN(64, s),
      nowMs: BigInt(startMs as bigint | number),
      activeRunnable: 0,
      timers: [],
      yields: [],
      waiters: new Map(),
      pumpScheduled: false,
      seq: 0,
    };
    getConcState(rt).mode = { kind: "sim", simCtx };
    simMarkRunnable(rt.activeFiber, simCtx);
    return BigInt(idx);
  },
  concSimExit(rt: RilRuntime, _prev: RilValue): RilValue {
    const exitingCtx = getConcState(rt).mode.simCtx;
    const saved = getConcState(rt).savedModes.pop();
    if (saved) getConcState(rt).mode = saved;
    if (exitingCtx && rt.activeFiber.simCtx === exitingCtx) {
      simMarkParkedOrDone(rt.activeFiber);
      rt.activeFiber.simCtx = getConcState(rt).mode.simCtx;
      if (getConcState(rt).mode.simCtx) {
        simMarkRunnable(rt.activeFiber, getConcState(rt).mode.simCtx);
      }
    }
    return $UNIT;
  },
  concHostEnter(rt: RilRuntime): bigint {
    const prev = getConcState(rt).mode;
    const idx = getConcState(rt).savedModes.length;
    getConcState(rt).savedModes.push(prev);
    getConcState(rt).mode = { kind: "host", simCtx: null };
    return BigInt(idx);
  },
  concHostExit(rt: RilRuntime, _prev: RilValue): RilValue {
    const saved = getConcState(rt).savedModes.pop();
    if (saved) getConcState(rt).mode = saved;
    return $UNIT;
  },
  concClockMs(rt: RilRuntime): bigint {
    const simCtx = getConcState(rt).mode.simCtx;
    if (simCtx) return simCtx.nowMs;
    return rt.host.timeNowMs ? rt.host.timeNowMs(rt) : 0n;
  },
  concClockNs(rt: RilRuntime): bigint {
    const simCtx = getConcState(rt).mode.simCtx;
    if (simCtx) return simCtx.nowMs * 1_000_000n;
    return rt.host.timeNowNs ? rt.host.timeNowNs(rt) : 0n;
  },
  concSleepMs(rt: RilRuntime, ms: RilValue): RilValue | AwaitSignal {
    const dur = BigInt(ms as bigint | number);
    const simCtx = getConcState(rt).mode.simCtx;
    if (simCtx) {
      const wakeMs = simCtx.nowMs + (dur > 0n ? dur : 0n);
      const fiber = rt.activeFiber;
      let entry!: JsConcTimer;
      const promise = new Promise<void>((resolve) => {
        entry = { wakeMs, seq: ++simCtx.seq, fiber, resolve, cancelled: false };
        simCtx.timers.push(entry);
      });
      return {
        $rilAwait: true,
        promise,
        onResolve: (): RilValue => $UNIT,
        cancel: (): void => {
          entry.cancelled = true;
        },
      };
    }
    return rt.host.timeSleepMs ? rt.host.timeSleepMs(rt, ms) : $UNIT;
  },
  concYield(rt: RilRuntime): RilValue | AwaitSignal {
    const simCtx = getConcState(rt).mode.simCtx;
    if (simCtx) {
      const fiber = rt.activeFiber;
      let entry!: JsConcYield;
      const promise = new Promise<void>((resolve) => {
        entry = { fiber, resolve, cancelled: false };
        simCtx.yields.push(entry);
      });
      return {
        $rilAwait: true,
        promise,
        onResolve: (): RilValue => $UNIT,
        cancel: (): void => {
          entry.cancelled = true;
        },
      };
    }
    return {
      $rilAwait: true,
      promise: Promise.resolve(),
      onResolve: (): RilValue => $UNIT,
    };
  },
  concScopeEnter(rt: RilRuntime): bigint {
    const id = getConcState(rt).nextId++;
    getConcState(rt).scopes.set(id, []);
    return BigInt(id);
  },
  concScopeExit(rt: RilRuntime, scopeId: RilValue): RilValue {
    const sid = Number(scopeId);
    const list = getConcState(rt).scopes.get(sid);
    getConcState(rt).scopes.delete(sid);
    if (list) {
      for (let i = list.length - 1; i >= 0; i--) {
        const tid = list[i]!;
        const task = getConcState(rt).tasks.get(tid);
        if (task) {
          if (!task.done) cancelFiber(rt, task.fiber);
          getConcState(rt).tasks.delete(tid);
        }
      }
    }
    return $UNIT;
  },
  concSpawn(rt: RilRuntime, scopeId: RilValue, taskClo: RilValue): bigint {
    const clo = $unwrapDraft(taskClo) as RilClosure;
    const tid = getConcState(rt).nextId++;
    const childFiber = createChildFiber(rt);
    const task: JsConcTask = {
      fiber: childFiber,
      promise: Promise.resolve($UNIT),
      waiters: [],
      done: false,
      value: $UNIT,
      panic: null,
    };
    const p = runAsync(rt, clo.fn, clo.env, [], childFiber, 0, (val) => {
      task.done = true;
      if (childFiber.unwindState === UNWIND_PANIC) {
        task.panic = childFiber.panicMessage ?? "panic in spawned task";
      } else {
        task.value = val;
      }
      // Synchronous waiter handoff: mark joining parents runnable BEFORE child parks/completes.
      const simCtx = fiberSimCtx(childFiber);
      for (const waiter of task.waiters) {
        if (simCtx) simCtx.waiters.delete(waiter.fiber);
        simMarkRunnable(waiter.fiber, simCtx);
      }
      task.waiters.length = 0;
    });
    (task as { promise: Promise<RilValue> }).promise = p;
    getConcState(rt).tasks.set(tid, task);
    const list = getConcState(rt).scopes.get(Number(scopeId));
    if (list) list.push(tid);
    return BigInt(tid);
  },
  concJoin(rt: RilRuntime, taskId: RilValue): RilValue | AwaitSignal {
    const task = getConcState(rt).tasks.get(Number(taskId));
    if (!task) {
      rt.raise("Conc::Task handle no longer exists");
      return $UNIT;
    }
    if (task.done) {
      if (task.panic !== null) {
        rt.raise(task.panic);
        return $UNIT;
      }
      return task.value;
    }
    const parentFiber = rt.activeFiber;
    const simCtx = fiberSimCtx(parentFiber);
    let rejectDeadlock!: (err: Error) => void;
    const deadlockPromise = new Promise<never>((_resolve, reject) => {
      rejectDeadlock = reject;
    });
    const waiter: JsSimWaiter = { fiber: parentFiber, reject: rejectDeadlock };
    task.waiters.push(waiter);
    if (simCtx) simCtx.waiters.set(parentFiber, rejectDeadlock);
    const racePromise = Promise.race([task.promise, deadlockPromise]);
    return {
      $rilAwait: true,
      promise: racePromise,
      onResolve: (): RilValue => {
        if (simCtx) simCtx.waiters.delete(parentFiber);
        if (task.panic !== null) {
          rt.raise(task.panic);
          return $UNIT;
        }
        return task.value;
      },
      onReject: (err: unknown): RilValue => {
        if (simCtx) simCtx.waiters.delete(parentFiber);
        rt.raise(err instanceof Error ? err.message : String(err));
        return $UNIT;
      },
      cancel: (): void => {
        if (simCtx) simCtx.waiters.delete(parentFiber);
        const idx = task.waiters.indexOf(waiter);
        if (idx >= 0) task.waiters.splice(idx, 1);
      },
    };
  },
  concRace(
    rt: RilRuntime,
    firstClo: RilValue,
    secondClo: RilValue,
    outSlot: RilValue[],
  ): RilValue | AwaitSignal {
    const c1 = $unwrapDraft(firstClo) as RilClosure;
    const c2 = $unwrapDraft(secondClo) as RilClosure;
    const parentFiber = rt.activeFiber;
    const simCtx = fiberSimCtx(parentFiber);
    const f1 = createChildFiber(rt);
    const f2 = createChildFiber(rt);
    let settled = false;
    let syncResult: { idx: bigint; val: RilValue; panic: string | null } | null = null;
    let resolveRace!: (res: { idx: bigint; val: RilValue; panic: string | null }) => void;
    let rejectRace!: (err: Error) => void;
    const promise = new Promise<{ idx: bigint; val: RilValue; panic: string | null }>(
      (resolve, reject) => {
        resolveRace = resolve;
        rejectRace = reject;
      },
    );
    const settleWinner = (idx: bigint, winner: RilFiber, loser: RilFiber, val: RilValue): void => {
      if (settled) return;
      settled = true;
      cancelFiber(rt, loser);
      const panic = winner.unwindState === UNWIND_PANIC ? (winner.panicMessage ?? "panic") : null;
      const res: { idx: bigint; val: RilValue; panic: string | null } = { idx, val, panic };
      syncResult = res;
      if (simCtx) {
        simCtx.waiters.delete(parentFiber);
        simMarkRunnable(parentFiber, simCtx);
      }
      resolveRace(res);
    };
    if (simCtx) simCtx.waiters.set(parentFiber, rejectRace);
    void runAsync(rt, c1.fn, c1.env, [], f1, 0, (v) => settleWinner(0n, f1, f2, v));
    if (!settled) {
      void runAsync(rt, c2.fn, c2.env, [], f2, 0, (v) => settleWinner(1n, f2, f1, v));
    }
    if (syncResult !== null) {
      const res = syncResult as { idx: bigint; val: RilValue; panic: string | null };
      if (simCtx) simCtx.waiters.delete(parentFiber);
      if (res.panic !== null) {
        rt.raise(res.panic);
        return 0n;
      }
      outSlot[0] = res.val;
      return res.idx;
    }
    return {
      $rilAwait: true,
      promise,
      onResolve: (raw: unknown): RilValue => {
        if (simCtx) simCtx.waiters.delete(parentFiber);
        const res = raw as { idx: bigint; val: RilValue; panic: string | null };
        if (res.panic !== null) {
          rt.raise(res.panic);
          return 0n;
        }
        outSlot[0] = res.val;
        return res.idx;
      },
      onReject: (err: unknown): RilValue => {
        if (simCtx) simCtx.waiters.delete(parentFiber);
        rt.raise(err instanceof Error ? err.message : String(err));
        return 0n;
      },
      cancel: (): void => {
        if (simCtx) simCtx.waiters.delete(parentFiber);
        if (!settled) {
          settled = true;
          cancelFiber(rt, f2);
          cancelFiber(rt, f1);
        }
      },
    };
  },
  concRaceAny(rt: RilRuntime, tasksArr: RilValue, outSlot: RilValue[]): RilValue | AwaitSignal {
    const arr = $unwrapDraft(tasksArr);
    if (!$isRilObj(arr) || arr.k !== K_ARR || arr.e.length === 0) {
      rt.raise("Conc::race_any requires a non-empty task array");
      return 0n;
    }
    const closures = arr.e.map((c) => $unwrapDraft(c) as RilClosure);
    const parentFiber = rt.activeFiber;
    const simCtx = fiberSimCtx(parentFiber);
    const fibers = closures.map(() => createChildFiber(rt));
    let settled = false;
    let syncResult: { idx: bigint; val: RilValue; panic: string | null } | null = null;
    let resolveRace!: (res: { idx: bigint; val: RilValue; panic: string | null }) => void;
    let rejectRace!: (err: Error) => void;
    const promise = new Promise<{ idx: bigint; val: RilValue; panic: string | null }>(
      (resolve, reject) => {
        resolveRace = resolve;
        rejectRace = reject;
      },
    );
    const settleWinner = (winIdx: number, val: RilValue): void => {
      if (settled) return;
      settled = true;
      for (let j = fibers.length - 1; j >= 0; j--) {
        if (j !== winIdx) cancelFiber(rt, fibers[j]!);
      }
      const winner = fibers[winIdx]!;
      const panic = winner.unwindState === UNWIND_PANIC ? (winner.panicMessage ?? "panic") : null;
      const res: { idx: bigint; val: RilValue; panic: string | null } = {
        idx: BigInt(winIdx),
        val,
        panic,
      };
      syncResult = res;
      if (simCtx) {
        simCtx.waiters.delete(parentFiber);
        simMarkRunnable(parentFiber, simCtx);
      }
      resolveRace(res);
    };
    if (simCtx) simCtx.waiters.set(parentFiber, rejectRace);
    for (let i = 0; i < closures.length; i++) {
      if (settled) break;
      const c = closures[i]!;
      const f = fibers[i]!;
      const idx = i;
      void runAsync(rt, c.fn, c.env, [], f, 0, (v) => settleWinner(idx, v));
    }
    if (syncResult !== null) {
      const res = syncResult as { idx: bigint; val: RilValue; panic: string | null };
      if (simCtx) simCtx.waiters.delete(parentFiber);
      if (res.panic !== null) {
        rt.raise(res.panic);
        return 0n;
      }
      outSlot[0] = res.val;
      return res.idx;
    }
    return {
      $rilAwait: true,
      promise,
      onResolve: (raw: unknown): RilValue => {
        if (simCtx) simCtx.waiters.delete(parentFiber);
        const res = raw as { idx: bigint; val: RilValue; panic: string | null };
        if (res.panic !== null) {
          rt.raise(res.panic);
          return 0n;
        }
        outSlot[0] = res.val;
        return res.idx;
      },
      onReject: (err: unknown): RilValue => {
        if (simCtx) simCtx.waiters.delete(parentFiber);
        rt.raise(err instanceof Error ? err.message : String(err));
        return 0n;
      },
      cancel: (): void => {
        if (simCtx) simCtx.waiters.delete(parentFiber);
        if (!settled) {
          settled = true;
          for (let j = fibers.length - 1; j >= 0; j--) {
            cancelFiber(rt, fibers[j]!);
          }
        }
      },
    };
  },
  concBlocking(rt: RilRuntime, workClo: RilValue): RilValue | AwaitSignal {
    const clo = $unwrapDraft(workClo) as RilClosure;
    const parentFiber = rt.activeFiber;
    const simCtx = getConcState(rt).mode.simCtx;
    const childFiber = createChildFiber(rt);
    let yieldEntry: JsConcYield | null = null;
    const start = simCtx
      ? new Promise<void>((resolve) => {
          yieldEntry = { fiber: childFiber, resolve, cancelled: false };
          simCtx.yields.push(yieldEntry);
        })
      : Promise.resolve();
    const promise = start.then(() =>
      runAsync(rt, clo.fn, clo.env, [], childFiber, 0, () => {
        if (simCtx) {
          simCtx.waiters.delete(parentFiber);
          simMarkRunnable(parentFiber, simCtx);
        }
      }),
    );
    return {
      $rilAwait: true,
      promise,
      onResolve: (raw: unknown): RilValue => {
        if (childFiber.unwindState === UNWIND_PANIC) {
          rt.raise(childFiber.panicMessage ?? "panic in Conc::blocking");
          return $UNIT;
        }
        return raw as RilValue;
      },
      cancel: (): void => {
        if (yieldEntry) yieldEntry.cancelled = true;
        cancelFiber(rt, childFiber);
      },
    };
  },
  concChanNew(rt: RilRuntime, cap: RilValue): bigint {
    const c = Math.max(1, Number(cap));
    const id = getConcState(rt).nextId++;
    getConcState(rt).chans.set(id, {
      cap: c,
      buf: [],
      txClosed: false,
      rxClosed: false,
      sendWaiters: [],
      recvWaiters: [],
    });
    return BigInt(id);
  },
  concChanTrySend(rt: RilRuntime, handle: RilValue, val: RilValue, modeFlags: RilValue): bigint {
    const ch = getConcState(rt).chans.get(Number(handle));
    if (!ch || ch.rxClosed || ch.txClosed) return 2n;
    if (ch.buf.length < ch.cap) {
      ch.buf.push([val, (Number(modeFlags) & 1) !== 0]);
      wakeOneConcWaiter(ch.recvWaiters);
      return 0n;
    }
    return 1n;
  },
  concChanSend(
    rt: RilRuntime,
    handle: RilValue,
    val: RilValue,
    modeFlags: RilValue,
  ): RilValue | AwaitSignal {
    const ch = getConcState(rt).chans.get(Number(handle));
    if (!ch || ch.rxClosed || ch.txClosed) return 2n;
    const isNew = (Number(modeFlags) & 1) !== 0;
    if (ch.buf.length < ch.cap) {
      ch.buf.push([val, isNew]);
      wakeOneConcWaiter(ch.recvWaiters);
      return 0n;
    }
    const fiber = rt.activeFiber;
    const simCtx = fiberSimCtx(fiber);
    let currentWaiter: JsConcChanWaiter | null = null;
    let cancelled = false;
    const promise = (async (): Promise<bigint> => {
      while (true) {
        if (cancelled || fiber.cancelled) return 2n;
        if (ch.rxClosed || ch.txClosed) return 2n;
        if (ch.buf.length < ch.cap) {
          ch.buf.push([val, isNew]);
          wakeOneConcWaiter(ch.recvWaiters);
          return 0n;
        }
        await new Promise<void>((resolve, reject) => {
          const w: JsConcChanWaiter = { fiber, resolve, reject, cancelled: false };
          currentWaiter = w;
          ch.sendWaiters.push(w);
          if (simCtx) simCtx.waiters.set(fiber, reject);
        });
        currentWaiter = null;
      }
    })();
    return {
      $rilAwait: true,
      promise,
      onResolve: (raw: unknown): RilValue => {
        if (simCtx) simCtx.waiters.delete(fiber);
        return raw as bigint;
      },
      onReject: (err: unknown): RilValue => {
        if (simCtx) simCtx.waiters.delete(fiber);
        rt.raise(err instanceof Error ? err.message : String(err));
        return 2n;
      },
      cancel: (): void => {
        cancelled = true;
        if (simCtx) simCtx.waiters.delete(fiber);
        if (currentWaiter) {
          currentWaiter.cancelled = true;
          const idx = ch.sendWaiters.indexOf(currentWaiter);
          if (idx >= 0) ch.sendWaiters.splice(idx, 1);
          currentWaiter = null;
        }
        if (ch.buf.length < ch.cap || ch.rxClosed || ch.txClosed) {
          wakeOneConcWaiter(ch.sendWaiters);
        }
      },
    };
  },
  concChanTryRecv(rt: RilRuntime, handle: RilValue, outBuf: RilValue[]): bigint {
    const ch = getConcState(rt).chans.get(Number(handle));
    if (!ch) return 2n;
    if (ch.buf.length > 0) {
      const [val] = ch.buf.shift()!;
      outBuf[0] = val;
      wakeOneConcWaiter(ch.sendWaiters);
      return 0n;
    }
    return ch.txClosed ? 2n : 1n;
  },
  concChanRecv(
    rt: RilRuntime,
    handle: RilValue,
    outBuf: RilValue[],
    modeFlags: RilValue,
  ): RilValue | AwaitSignal {
    const ch = getConcState(rt).chans.get(Number(handle));
    if (!ch) return 2n;
    const isRecvNew = (Number(modeFlags) & 1) !== 0;
    if (ch.buf.length > 0) {
      const [rawVal, wasNew] = ch.buf.shift()!;
      outBuf[0] = isRecvNew && !wasNew ? $clone(rt, rawVal) : rawVal;
      wakeOneConcWaiter(ch.sendWaiters);
      return 0n;
    }
    if (ch.txClosed) return 2n;
    const fiber = rt.activeFiber;
    const simCtx = fiberSimCtx(fiber);
    let currentWaiter: JsConcChanWaiter | null = null;
    let cancelled = false;
    const promise = (async (): Promise<bigint> => {
      while (true) {
        if (cancelled || fiber.cancelled) return 2n;
        if (ch.buf.length > 0) {
          const [rawVal, wasNew] = ch.buf.shift()!;
          outBuf[0] = isRecvNew && !wasNew ? $clone(rt, rawVal) : rawVal;
          wakeOneConcWaiter(ch.sendWaiters);
          return 0n;
        }
        if (ch.txClosed) return 2n;
        await new Promise<void>((resolve, reject) => {
          const w: JsConcChanWaiter = { fiber, resolve, reject, cancelled: false };
          currentWaiter = w;
          ch.recvWaiters.push(w);
          if (simCtx) simCtx.waiters.set(fiber, reject);
        });
        currentWaiter = null;
      }
    })();
    return {
      $rilAwait: true,
      promise,
      onResolve: (raw: unknown): RilValue => {
        if (simCtx) simCtx.waiters.delete(fiber);
        return raw as bigint;
      },
      onReject: (err: unknown): RilValue => {
        if (simCtx) simCtx.waiters.delete(fiber);
        rt.raise(err instanceof Error ? err.message : String(err));
        return 2n;
      },
      cancel: (): void => {
        cancelled = true;
        if (simCtx) simCtx.waiters.delete(fiber);
        if (currentWaiter) {
          currentWaiter.cancelled = true;
          const idx = ch.recvWaiters.indexOf(currentWaiter);
          if (idx >= 0) ch.recvWaiters.splice(idx, 1);
          currentWaiter = null;
        }
        if (ch.buf.length > 0 || ch.txClosed) {
          wakeOneConcWaiter(ch.recvWaiters);
        }
      },
    };
  },
  concChanCloseTx(rt: RilRuntime, handle: RilValue): RilValue {
    const id = Number(handle);
    const ch = getConcState(rt).chans.get(id);
    if (ch) {
      ch.txClosed = true;
      wakeAllConcWaiters(ch.recvWaiters);
      if (ch.rxClosed && ch.buf.length === 0) getConcState(rt).chans.delete(id);
    }
    return $UNIT;
  },
  concChanCloseRx(rt: RilRuntime, handle: RilValue): RilValue {
    const id = Number(handle);
    const ch = getConcState(rt).chans.get(id);
    if (ch) {
      ch.rxClosed = true;
      ch.buf.length = 0;
      wakeAllConcWaiters(ch.sendWaiters);
      if (ch.txClosed) getConcState(rt).chans.delete(id);
    }
    return $UNIT;
  },
  concWatchNew(rt: RilRuntime, init: RilValue): bigint {
    const id = getConcState(rt).nextId++;
    getConcState(rt).watches.set(id, { val: init, version: 0n, closed: false, waiters: [] });
    return BigInt(id);
  },
  concWatchSend(rt: RilRuntime, handle: RilValue, val: RilValue): RilValue {
    const w = getConcState(rt).watches.get(Number(handle));
    if (w && !w.closed) {
      w.val = val;
      w.version += 1n;
      wakeAllConcWaiters(w.waiters);
    }
    return $UNIT;
  },
  concWatchLatest(rt: RilRuntime, handle: RilValue, outSlot: RilValue[]): bigint {
    const w = getConcState(rt).watches.get(Number(handle));
    if (!w) {
      outSlot[0] = $UNIT;
      return 0n;
    }
    outSlot[0] = w.val;
    return w.version;
  },
  concWatchChanged(
    rt: RilRuntime,
    handle: RilValue,
    since: RilValue,
    outSlot: RilValue[],
  ): RilValue | AwaitSignal {
    const w = getConcState(rt).watches.get(Number(handle));
    if (!w) return -1n;
    const sinceVer = BigInt(since as bigint | number);
    if (w.version > sinceVer) {
      outSlot[0] = w.val;
      return w.version;
    }
    if (w.closed) return -1n;
    const fiber = rt.activeFiber;
    const simCtx = fiberSimCtx(fiber);
    let currentWaiter: JsConcChanWaiter | null = null;
    let cancelled = false;
    const promise = (async (): Promise<bigint> => {
      while (true) {
        if (cancelled || fiber.cancelled) return -1n;
        if (w.version > sinceVer) {
          outSlot[0] = w.val;
          return w.version;
        }
        if (w.closed) return -1n;
        await new Promise<void>((resolve, reject) => {
          const waiter: JsConcChanWaiter = { fiber, resolve, reject, cancelled: false };
          currentWaiter = waiter;
          w.waiters.push(waiter);
          if (simCtx) simCtx.waiters.set(fiber, reject);
        });
        currentWaiter = null;
      }
    })();
    return {
      $rilAwait: true,
      promise,
      onResolve: (raw: unknown): RilValue => {
        if (simCtx) simCtx.waiters.delete(fiber);
        return raw as bigint;
      },
      onReject: (err: unknown): RilValue => {
        if (simCtx) simCtx.waiters.delete(fiber);
        rt.raise(err instanceof Error ? err.message : String(err));
        return -1n;
      },
      cancel: (): void => {
        cancelled = true;
        if (simCtx) simCtx.waiters.delete(fiber);
        if (currentWaiter) {
          currentWaiter.cancelled = true;
          const idx = w.waiters.indexOf(currentWaiter);
          if (idx >= 0) w.waiters.splice(idx, 1);
          currentWaiter = null;
        }
      },
    };
  },
  concWatchClose(rt: RilRuntime, handle: RilValue): RilValue {
    const w = getConcState(rt).watches.get(Number(handle));
    if (w) {
      w.closed = true;
      wakeAllConcWaiters(w.waiters);
    }
    return $UNIT;
  },
});
