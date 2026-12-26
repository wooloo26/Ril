// @ril/runtime/ops_conc — Structured fiber concurrency, deterministic sim scheduler, channels & watch.
import { $clone, $isRilObj, $UNIT, $unwrapDraft, K_ARR, } from "./values.js";
import { cancelFiber, cloneFiberHandlers, createFiber, registerConcHooks, registerOps, runAsync, UNWIND_PANIC, } from "./vm_core.js";
const CONC_STATES = new WeakMap();
function getConcState(rt) {
    let st = CONC_STATES.get(rt);
    if (!st) {
        st = createConcState();
        CONC_STATES.set(rt, st);
    }
    return st;
}
function fiberSimCtx(fiber) {
    return fiber.simCtx;
}
function createChildFiber(rt) {
    const child = createFiber();
    child.simCtx = getConcState(rt).mode.simCtx;
    cloneFiberHandlers(rt, child);
    return child;
}
function createConcState() {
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
function wakeOneConcWaiter(list) {
    while (list.length > 0) {
        const w = list.shift();
        if (w.cancelled || w.fiber.cancelled)
            continue;
        const sctx = fiberSimCtx(w.fiber);
        if (sctx)
            sctx.waiters.delete(w.fiber);
        simMarkRunnable(w.fiber, sctx);
        w.resolve();
        return;
    }
}
function wakeAllConcWaiters(list) {
    const pending = list.splice(0);
    for (const w of pending) {
        if (w.cancelled || w.fiber.cancelled)
            continue;
        const sctx = fiberSimCtx(w.fiber);
        if (sctx)
            sctx.waiters.delete(w.fiber);
        simMarkRunnable(w.fiber, sctx);
        w.resolve();
    }
}
function concNextRand(ctx) {
    let x = ctx.rng === 0n ? 0x9e3779b97f4a7c15n : ctx.rng;
    x ^= x >> 12n;
    x ^= BigInt.asUintN(64, x << 25n);
    x ^= x >> 27n;
    ctx.rng = BigInt.asUintN(64, x);
    return BigInt.asUintN(64, x * 0x2545f4914f6cdd1dn);
}
function simMarkRunnable(fiber, ctx) {
    if (!ctx)
        return;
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
function simMarkParkedOrDone(fiber) {
    const ctx = fiber.simCtx;
    if (!ctx)
        return;
    if (fiber.simRunnable) {
        fiber.simRunnable = false;
        ctx.activeRunnable = Math.max(0, ctx.activeRunnable - 1);
    }
    if (ctx.activeRunnable === 0) {
        scheduleSimPump(ctx);
    }
}
function scheduleSimPump(ctx) {
    if (ctx.pumpScheduled)
        return;
    ctx.pumpScheduled = true;
    Promise.resolve().then(() => {
        ctx.pumpScheduled = false;
        if (ctx.activeRunnable > 0)
            return;
        // Scrub cancelled yields and wake one deterministically via PRNG.
        const liveYields = ctx.yields.filter((y) => !y.cancelled && !y.fiber.cancelled);
        ctx.yields.length = 0;
        ctx.yields.push(...liveYields);
        if (ctx.yields.length > 0) {
            const idx = ctx.yields.length > 1 ? Number(concNextRand(ctx) % BigInt(ctx.yields.length)) : 0;
            const picked = ctx.yields.splice(idx, 1)[0];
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
                const cur = ctx.timers[i];
                const best = ctx.timers[bestIdx];
                if (cur.wakeMs < best.wakeMs || (cur.wakeMs === best.wakeMs && cur.seq < best.seq)) {
                    bestIdx = i;
                }
            }
            const next = ctx.timers.splice(bestIdx, 1)[0];
            if (next.wakeMs > ctx.nowMs)
                ctx.nowMs = next.wakeMs;
            simMarkRunnable(next.fiber, ctx);
            next.resolve();
            return;
        }
        // No runnable fibers, no yields, no timers, yet waiters remain parked -> deterministic deadlock.
        if (ctx.waiters.size > 0) {
            const err = new Error("Conc::sim deadlock: all fibers parked with no runnable tasks or pending timers");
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
    onFiberCancel(fiber) {
        const simCtx = fiber.simCtx;
        if (simCtx)
            simCtx.waiters.delete(fiber);
    },
    onFiberRunnable(fiber) {
        simMarkRunnable(fiber, fiber.simCtx);
    },
    onFiberParkedOrDone(fiber) {
        simMarkParkedOrDone(fiber);
    },
});
registerOps({
    concSimEnter(rt, seed, startMs) {
        const prev = getConcState(rt).mode;
        const idx = getConcState(rt).savedModes.length;
        getConcState(rt).savedModes.push(prev);
        const s = BigInt(seed);
        const simCtx = {
            rng: s === 0n ? 1n : BigInt.asUintN(64, s),
            nowMs: BigInt(startMs),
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
    concSimExit(rt, _prev) {
        const exitingCtx = getConcState(rt).mode.simCtx;
        const saved = getConcState(rt).savedModes.pop();
        if (saved)
            getConcState(rt).mode = saved;
        if (exitingCtx && rt.activeFiber.simCtx === exitingCtx) {
            simMarkParkedOrDone(rt.activeFiber);
            rt.activeFiber.simCtx = getConcState(rt).mode.simCtx;
            if (getConcState(rt).mode.simCtx) {
                simMarkRunnable(rt.activeFiber, getConcState(rt).mode.simCtx);
            }
        }
        return $UNIT;
    },
    concHostEnter(rt) {
        const prev = getConcState(rt).mode;
        const idx = getConcState(rt).savedModes.length;
        getConcState(rt).savedModes.push(prev);
        getConcState(rt).mode = { kind: "host", simCtx: null };
        return BigInt(idx);
    },
    concHostExit(rt, _prev) {
        const saved = getConcState(rt).savedModes.pop();
        if (saved)
            getConcState(rt).mode = saved;
        return $UNIT;
    },
    concClockMs(rt) {
        const simCtx = getConcState(rt).mode.simCtx;
        if (simCtx)
            return simCtx.nowMs;
        return rt.host.timeNowMs ? rt.host.timeNowMs(rt) : 0n;
    },
    concClockNs(rt) {
        const simCtx = getConcState(rt).mode.simCtx;
        if (simCtx)
            return simCtx.nowMs * 1000000n;
        return rt.host.timeNowNs ? rt.host.timeNowNs(rt) : 0n;
    },
    concSleepMs(rt, ms) {
        const dur = BigInt(ms);
        const simCtx = getConcState(rt).mode.simCtx;
        if (simCtx) {
            const wakeMs = simCtx.nowMs + (dur > 0n ? dur : 0n);
            const fiber = rt.activeFiber;
            let entry;
            const promise = new Promise((resolve) => {
                entry = { wakeMs, seq: ++simCtx.seq, fiber, resolve, cancelled: false };
                simCtx.timers.push(entry);
            });
            return {
                $rilAwait: true,
                promise,
                onResolve: () => $UNIT,
                cancel: () => {
                    entry.cancelled = true;
                },
            };
        }
        return rt.host.timeSleepMs ? rt.host.timeSleepMs(rt, ms) : $UNIT;
    },
    concYield(rt) {
        const simCtx = getConcState(rt).mode.simCtx;
        if (simCtx) {
            const fiber = rt.activeFiber;
            let entry;
            const promise = new Promise((resolve) => {
                entry = { fiber, resolve, cancelled: false };
                simCtx.yields.push(entry);
            });
            return {
                $rilAwait: true,
                promise,
                onResolve: () => $UNIT,
                cancel: () => {
                    entry.cancelled = true;
                },
            };
        }
        return {
            $rilAwait: true,
            promise: Promise.resolve(),
            onResolve: () => $UNIT,
        };
    },
    concScopeEnter(rt) {
        const id = getConcState(rt).nextId++;
        getConcState(rt).scopes.set(id, []);
        return BigInt(id);
    },
    concScopeExit(rt, scopeId) {
        const sid = Number(scopeId);
        const list = getConcState(rt).scopes.get(sid);
        getConcState(rt).scopes.delete(sid);
        if (list) {
            for (let i = list.length - 1; i >= 0; i--) {
                const tid = list[i];
                const task = getConcState(rt).tasks.get(tid);
                if (task) {
                    if (!task.done)
                        cancelFiber(rt, task.fiber);
                    getConcState(rt).tasks.delete(tid);
                }
            }
        }
        return $UNIT;
    },
    concSpawn(rt, scopeId, taskClo) {
        const clo = $unwrapDraft(taskClo);
        const tid = getConcState(rt).nextId++;
        const childFiber = createChildFiber(rt);
        const task = {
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
            }
            else {
                task.value = val;
            }
            // Synchronous waiter handoff: mark joining parents runnable BEFORE child parks/completes.
            const simCtx = fiberSimCtx(childFiber);
            for (const waiter of task.waiters) {
                if (simCtx)
                    simCtx.waiters.delete(waiter.fiber);
                simMarkRunnable(waiter.fiber, simCtx);
            }
            task.waiters.length = 0;
        });
        task.promise = p;
        getConcState(rt).tasks.set(tid, task);
        const list = getConcState(rt).scopes.get(Number(scopeId));
        if (list)
            list.push(tid);
        return BigInt(tid);
    },
    concJoin(rt, taskId) {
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
        let rejectDeadlock;
        const deadlockPromise = new Promise((_resolve, reject) => {
            rejectDeadlock = reject;
        });
        const waiter = { fiber: parentFiber, reject: rejectDeadlock };
        task.waiters.push(waiter);
        if (simCtx)
            simCtx.waiters.set(parentFiber, rejectDeadlock);
        const racePromise = Promise.race([task.promise, deadlockPromise]);
        return {
            $rilAwait: true,
            promise: racePromise,
            onResolve: () => {
                if (simCtx)
                    simCtx.waiters.delete(parentFiber);
                if (task.panic !== null) {
                    rt.raise(task.panic);
                    return $UNIT;
                }
                return task.value;
            },
            onReject: (err) => {
                if (simCtx)
                    simCtx.waiters.delete(parentFiber);
                rt.raise(err instanceof Error ? err.message : String(err));
                return $UNIT;
            },
            cancel: () => {
                if (simCtx)
                    simCtx.waiters.delete(parentFiber);
                const idx = task.waiters.indexOf(waiter);
                if (idx >= 0)
                    task.waiters.splice(idx, 1);
            },
        };
    },
    concRace(rt, firstClo, secondClo, outSlot) {
        const c1 = $unwrapDraft(firstClo);
        const c2 = $unwrapDraft(secondClo);
        const parentFiber = rt.activeFiber;
        const simCtx = fiberSimCtx(parentFiber);
        const f1 = createChildFiber(rt);
        const f2 = createChildFiber(rt);
        let settled = false;
        let syncResult = null;
        let resolveRace;
        let rejectRace;
        const promise = new Promise((resolve, reject) => {
            resolveRace = resolve;
            rejectRace = reject;
        });
        const settleWinner = (idx, winner, loser, val) => {
            if (settled)
                return;
            settled = true;
            cancelFiber(rt, loser);
            const panic = winner.unwindState === UNWIND_PANIC ? (winner.panicMessage ?? "panic") : null;
            const res = { idx, val, panic };
            syncResult = res;
            if (simCtx) {
                simCtx.waiters.delete(parentFiber);
                simMarkRunnable(parentFiber, simCtx);
            }
            resolveRace(res);
        };
        if (simCtx)
            simCtx.waiters.set(parentFiber, rejectRace);
        void runAsync(rt, c1.fn, c1.env, [], f1, 0, (v) => settleWinner(0n, f1, f2, v));
        if (!settled) {
            void runAsync(rt, c2.fn, c2.env, [], f2, 0, (v) => settleWinner(1n, f2, f1, v));
        }
        if (syncResult !== null) {
            const res = syncResult;
            if (simCtx)
                simCtx.waiters.delete(parentFiber);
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
            onResolve: (raw) => {
                if (simCtx)
                    simCtx.waiters.delete(parentFiber);
                const res = raw;
                if (res.panic !== null) {
                    rt.raise(res.panic);
                    return 0n;
                }
                outSlot[0] = res.val;
                return res.idx;
            },
            onReject: (err) => {
                if (simCtx)
                    simCtx.waiters.delete(parentFiber);
                rt.raise(err instanceof Error ? err.message : String(err));
                return 0n;
            },
            cancel: () => {
                if (simCtx)
                    simCtx.waiters.delete(parentFiber);
                if (!settled) {
                    settled = true;
                    cancelFiber(rt, f2);
                    cancelFiber(rt, f1);
                }
            },
        };
    },
    concRaceAny(rt, tasksArr, outSlot) {
        const arr = $unwrapDraft(tasksArr);
        if (!$isRilObj(arr) || arr.k !== K_ARR || arr.e.length === 0) {
            rt.raise("Conc::race_any requires a non-empty task array");
            return 0n;
        }
        const closures = arr.e.map((c) => $unwrapDraft(c));
        const parentFiber = rt.activeFiber;
        const simCtx = fiberSimCtx(parentFiber);
        const fibers = closures.map(() => createChildFiber(rt));
        let settled = false;
        let syncResult = null;
        let resolveRace;
        let rejectRace;
        const promise = new Promise((resolve, reject) => {
            resolveRace = resolve;
            rejectRace = reject;
        });
        const settleWinner = (winIdx, val) => {
            if (settled)
                return;
            settled = true;
            for (let j = fibers.length - 1; j >= 0; j--) {
                if (j !== winIdx)
                    cancelFiber(rt, fibers[j]);
            }
            const winner = fibers[winIdx];
            const panic = winner.unwindState === UNWIND_PANIC ? (winner.panicMessage ?? "panic") : null;
            const res = {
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
        if (simCtx)
            simCtx.waiters.set(parentFiber, rejectRace);
        for (let i = 0; i < closures.length; i++) {
            if (settled)
                break;
            const c = closures[i];
            const f = fibers[i];
            const idx = i;
            void runAsync(rt, c.fn, c.env, [], f, 0, (v) => settleWinner(idx, v));
        }
        if (syncResult !== null) {
            const res = syncResult;
            if (simCtx)
                simCtx.waiters.delete(parentFiber);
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
            onResolve: (raw) => {
                if (simCtx)
                    simCtx.waiters.delete(parentFiber);
                const res = raw;
                if (res.panic !== null) {
                    rt.raise(res.panic);
                    return 0n;
                }
                outSlot[0] = res.val;
                return res.idx;
            },
            onReject: (err) => {
                if (simCtx)
                    simCtx.waiters.delete(parentFiber);
                rt.raise(err instanceof Error ? err.message : String(err));
                return 0n;
            },
            cancel: () => {
                if (simCtx)
                    simCtx.waiters.delete(parentFiber);
                if (!settled) {
                    settled = true;
                    for (let j = fibers.length - 1; j >= 0; j--) {
                        cancelFiber(rt, fibers[j]);
                    }
                }
            },
        };
    },
    concBlocking(rt, workClo) {
        const clo = $unwrapDraft(workClo);
        const parentFiber = rt.activeFiber;
        const simCtx = getConcState(rt).mode.simCtx;
        const childFiber = createChildFiber(rt);
        let yieldEntry = null;
        const start = simCtx
            ? new Promise((resolve) => {
                yieldEntry = { fiber: childFiber, resolve, cancelled: false };
                simCtx.yields.push(yieldEntry);
            })
            : Promise.resolve();
        const promise = start.then(() => runAsync(rt, clo.fn, clo.env, [], childFiber, 0, () => {
            if (simCtx) {
                simCtx.waiters.delete(parentFiber);
                simMarkRunnable(parentFiber, simCtx);
            }
        }));
        return {
            $rilAwait: true,
            promise,
            onResolve: (raw) => {
                if (childFiber.unwindState === UNWIND_PANIC) {
                    rt.raise(childFiber.panicMessage ?? "panic in Conc::blocking");
                    return $UNIT;
                }
                return raw;
            },
            cancel: () => {
                if (yieldEntry)
                    yieldEntry.cancelled = true;
                cancelFiber(rt, childFiber);
            },
        };
    },
    concChanNew(rt, cap) {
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
    concChanTrySend(rt, handle, val, modeFlags) {
        const ch = getConcState(rt).chans.get(Number(handle));
        if (!ch || ch.rxClosed || ch.txClosed)
            return 2n;
        if (ch.buf.length < ch.cap) {
            ch.buf.push([val, (Number(modeFlags) & 1) !== 0]);
            wakeOneConcWaiter(ch.recvWaiters);
            return 0n;
        }
        return 1n;
    },
    concChanSend(rt, handle, val, modeFlags) {
        const ch = getConcState(rt).chans.get(Number(handle));
        if (!ch || ch.rxClosed || ch.txClosed)
            return 2n;
        const isNew = (Number(modeFlags) & 1) !== 0;
        if (ch.buf.length < ch.cap) {
            ch.buf.push([val, isNew]);
            wakeOneConcWaiter(ch.recvWaiters);
            return 0n;
        }
        const fiber = rt.activeFiber;
        const simCtx = fiberSimCtx(fiber);
        let currentWaiter = null;
        let cancelled = false;
        const promise = (async () => {
            while (true) {
                if (cancelled || fiber.cancelled)
                    return 2n;
                if (ch.rxClosed || ch.txClosed)
                    return 2n;
                if (ch.buf.length < ch.cap) {
                    ch.buf.push([val, isNew]);
                    wakeOneConcWaiter(ch.recvWaiters);
                    return 0n;
                }
                await new Promise((resolve, reject) => {
                    const w = { fiber, resolve, reject, cancelled: false };
                    currentWaiter = w;
                    ch.sendWaiters.push(w);
                    if (simCtx)
                        simCtx.waiters.set(fiber, reject);
                });
                currentWaiter = null;
            }
        })();
        return {
            $rilAwait: true,
            promise,
            onResolve: (raw) => {
                if (simCtx)
                    simCtx.waiters.delete(fiber);
                return raw;
            },
            onReject: (err) => {
                if (simCtx)
                    simCtx.waiters.delete(fiber);
                rt.raise(err instanceof Error ? err.message : String(err));
                return 2n;
            },
            cancel: () => {
                cancelled = true;
                if (simCtx)
                    simCtx.waiters.delete(fiber);
                if (currentWaiter) {
                    currentWaiter.cancelled = true;
                    const idx = ch.sendWaiters.indexOf(currentWaiter);
                    if (idx >= 0)
                        ch.sendWaiters.splice(idx, 1);
                    currentWaiter = null;
                }
                if (ch.buf.length < ch.cap || ch.rxClosed || ch.txClosed) {
                    wakeOneConcWaiter(ch.sendWaiters);
                }
            },
        };
    },
    concChanTryRecv(rt, handle, outBuf) {
        const ch = getConcState(rt).chans.get(Number(handle));
        if (!ch)
            return 2n;
        if (ch.buf.length > 0) {
            const [val] = ch.buf.shift();
            outBuf[0] = val;
            wakeOneConcWaiter(ch.sendWaiters);
            return 0n;
        }
        return ch.txClosed ? 2n : 1n;
    },
    concChanRecv(rt, handle, outBuf, modeFlags) {
        const ch = getConcState(rt).chans.get(Number(handle));
        if (!ch)
            return 2n;
        const isRecvNew = (Number(modeFlags) & 1) !== 0;
        if (ch.buf.length > 0) {
            const [rawVal, wasNew] = ch.buf.shift();
            outBuf[0] = isRecvNew && !wasNew ? $clone(rt, rawVal) : rawVal;
            wakeOneConcWaiter(ch.sendWaiters);
            return 0n;
        }
        if (ch.txClosed)
            return 2n;
        const fiber = rt.activeFiber;
        const simCtx = fiberSimCtx(fiber);
        let currentWaiter = null;
        let cancelled = false;
        const promise = (async () => {
            while (true) {
                if (cancelled || fiber.cancelled)
                    return 2n;
                if (ch.buf.length > 0) {
                    const [rawVal, wasNew] = ch.buf.shift();
                    outBuf[0] = isRecvNew && !wasNew ? $clone(rt, rawVal) : rawVal;
                    wakeOneConcWaiter(ch.sendWaiters);
                    return 0n;
                }
                if (ch.txClosed)
                    return 2n;
                await new Promise((resolve, reject) => {
                    const w = { fiber, resolve, reject, cancelled: false };
                    currentWaiter = w;
                    ch.recvWaiters.push(w);
                    if (simCtx)
                        simCtx.waiters.set(fiber, reject);
                });
                currentWaiter = null;
            }
        })();
        return {
            $rilAwait: true,
            promise,
            onResolve: (raw) => {
                if (simCtx)
                    simCtx.waiters.delete(fiber);
                return raw;
            },
            onReject: (err) => {
                if (simCtx)
                    simCtx.waiters.delete(fiber);
                rt.raise(err instanceof Error ? err.message : String(err));
                return 2n;
            },
            cancel: () => {
                cancelled = true;
                if (simCtx)
                    simCtx.waiters.delete(fiber);
                if (currentWaiter) {
                    currentWaiter.cancelled = true;
                    const idx = ch.recvWaiters.indexOf(currentWaiter);
                    if (idx >= 0)
                        ch.recvWaiters.splice(idx, 1);
                    currentWaiter = null;
                }
                if (ch.buf.length > 0 || ch.txClosed) {
                    wakeOneConcWaiter(ch.recvWaiters);
                }
            },
        };
    },
    concChanCloseTx(rt, handle) {
        const id = Number(handle);
        const ch = getConcState(rt).chans.get(id);
        if (ch) {
            ch.txClosed = true;
            wakeAllConcWaiters(ch.recvWaiters);
            if (ch.rxClosed && ch.buf.length === 0)
                getConcState(rt).chans.delete(id);
        }
        return $UNIT;
    },
    concChanCloseRx(rt, handle) {
        const id = Number(handle);
        const ch = getConcState(rt).chans.get(id);
        if (ch) {
            ch.rxClosed = true;
            ch.buf.length = 0;
            wakeAllConcWaiters(ch.sendWaiters);
            if (ch.txClosed)
                getConcState(rt).chans.delete(id);
        }
        return $UNIT;
    },
    concWatchNew(rt, init) {
        const id = getConcState(rt).nextId++;
        getConcState(rt).watches.set(id, { val: init, version: 0n, closed: false, waiters: [] });
        return BigInt(id);
    },
    concWatchSend(rt, handle, val) {
        const w = getConcState(rt).watches.get(Number(handle));
        if (w && !w.closed) {
            w.val = val;
            w.version += 1n;
            wakeAllConcWaiters(w.waiters);
        }
        return $UNIT;
    },
    concWatchLatest(rt, handle, outSlot) {
        const w = getConcState(rt).watches.get(Number(handle));
        if (!w) {
            outSlot[0] = $UNIT;
            return 0n;
        }
        outSlot[0] = w.val;
        return w.version;
    },
    concWatchChanged(rt, handle, since, outSlot) {
        const w = getConcState(rt).watches.get(Number(handle));
        if (!w)
            return -1n;
        const sinceVer = BigInt(since);
        if (w.version > sinceVer) {
            outSlot[0] = w.val;
            return w.version;
        }
        if (w.closed)
            return -1n;
        const fiber = rt.activeFiber;
        const simCtx = fiberSimCtx(fiber);
        let currentWaiter = null;
        let cancelled = false;
        const promise = (async () => {
            while (true) {
                if (cancelled || fiber.cancelled)
                    return -1n;
                if (w.version > sinceVer) {
                    outSlot[0] = w.val;
                    return w.version;
                }
                if (w.closed)
                    return -1n;
                await new Promise((resolve, reject) => {
                    const waiter = { fiber, resolve, reject, cancelled: false };
                    currentWaiter = waiter;
                    w.waiters.push(waiter);
                    if (simCtx)
                        simCtx.waiters.set(fiber, reject);
                });
                currentWaiter = null;
            }
        })();
        return {
            $rilAwait: true,
            promise,
            onResolve: (raw) => {
                if (simCtx)
                    simCtx.waiters.delete(fiber);
                return raw;
            },
            onReject: (err) => {
                if (simCtx)
                    simCtx.waiters.delete(fiber);
                rt.raise(err instanceof Error ? err.message : String(err));
                return -1n;
            },
            cancel: () => {
                cancelled = true;
                if (simCtx)
                    simCtx.waiters.delete(fiber);
                if (currentWaiter) {
                    currentWaiter.cancelled = true;
                    const idx = w.waiters.indexOf(currentWaiter);
                    if (idx >= 0)
                        w.waiters.splice(idx, 1);
                    currentWaiter = null;
                }
            },
        };
    },
    concWatchClose(rt, handle) {
        const w = getConcState(rt).watches.get(Number(handle));
        if (w) {
            w.closed = true;
            wakeAllConcWaiters(w.waiters);
        }
        return $UNIT;
    },
});
