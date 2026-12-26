// @ril/runtime/vm — Generator-Stack Trampoline VM with separate callStack & handlerStack,
// 5 UnwindState discriminants, cleanup: true suspension, 7 HandlerArmKinds, one-shot ctl,
// Ctl::unwind LIFO defer unwinding, and transparent @Ffi::Async Promise suspension.
import { $clone, $cmp, $codePoints, $decodeUtf8, $draftAbort, $draftBegin, $draftChild, $draftCommit, $draftInsert, $draftRead, $encodeUtf8, $eq, $err, $inspectStr, $inspectTyped, $intDiv, $intRem, $intShl, $intShr, $isRilObj, $mathRound, $mkArr, $mkBytes, $mkClo, $mkCtl, $mkMap, $mkRec, $mkStr, $mkSum, $mkTup, $NONE, $ok, $parseF64, $some, $text, $UNIT, $UNWIND_PROPAGATE, $unitTag, $unwrapDraft, K_ARR, K_BYTES, K_CLO, K_CTL, K_HANDLE, K_MAP, K_REC, K_STR, K_SUM, K_TUP, TAG_ERR, } from "./values.js";
// Trampoline command ops yielded by generated function* frames
export const OP_CALL = 1;
export const OP_CALL_CLOSURE = 2;
export const OP_CALL_FN_HANDLER = 3;
export const OP_WITH_CTL = 4;
export const OP_PERFORM_CTL = 5;
export const OP_RESUME_CTL = 6;
export const OP_ABORT_CTL = 7;
export const OP_AWAIT = 8;
export const OP_FOREIGN = 9;
// Frame kinds on rt.callStack
const FRAME_FN = 0;
const FRAME_LEAVE_FN_HANDLER = 1;
const FRAME_CTL_PROMPT = 2;
const FRAME_UNWIND_STOP = 3;
const FRAME_CLEANUP_GUARD = 4;
// UnwindState discriminants (matching lang-abi/src/ctl.rs)
export const UNWIND_NONE = 0;
export const UNWIND_PANIC = 1;
export const UNWIND_ABORT = 2;
export const UNWIND_CTL_ABORT = 3;
export const UNWIND_EXIT = 4;
export const UNWIND_OOM = 5;
// @ril-section: ARENA
const ARENA_OWNER_MAP = new WeakMap();
function packedElemSize(kind) {
    switch (kind) {
        case 3:
        case 4:
            return 1;
        case 5:
        case 6:
            return 2;
        case 7:
        case 8:
        case 9:
            return 4;
        default:
            return 8;
    }
}
function chargeArena(rt, arena, bytes) {
    if (!arena)
        return true;
    const aligned = (bytes + 7) & ~7;
    const next = arena.used + aligned;
    if (arena.fixed && next > arena.cap) {
        rt.unwindState = UNWIND_OOM;
        return false;
    }
    arena.used = next;
    if (!arena.fixed && arena.used > arena.cap) {
        arena.cap = Math.max(arena.cap * 2, arena.used);
    }
    return true;
}
// @ril-end-section
// @ril-section: SYS_BUF
function mkSysBufTypedArray(elemSize, elemKind, len) {
    if (elemKind === 6 && elemSize === 4)
        return new Float32Array(len);
    if (elemKind === 2 && elemSize === 8)
        return new Float64Array(len);
    if (elemKind === 4 && elemSize === 8)
        return new BigUint64Array(len);
    if (elemKind === 5 && elemSize === 8)
        return new BigInt64Array(len);
    if (elemKind === 0) {
        if (elemSize === 1)
            return new Uint8Array(len);
        if (elemSize === 2)
            return new Uint16Array(len);
        if (elemSize === 4)
            return new Uint32Array(len);
    }
    if (elemKind === 1) {
        if (elemSize === 1)
            return new Int8Array(len);
        if (elemSize === 2)
            return new Int16Array(len);
        if (elemSize === 4)
            return new Int32Array(len);
    }
    return null;
}
function fillSysBufTyped(view, val, start, end) {
    if (start >= end)
        return;
    if (view instanceof BigUint64Array) {
        view.fill(BigInt.asUintN(64, BigInt(val)), start, end);
    }
    else if (view instanceof BigInt64Array) {
        view.fill(BigInt.asIntN(64, BigInt(val)), start, end);
    }
    else {
        view.fill(Number(val), start, end);
    }
}
// @ril-end-section
// HandlerArmKind discriminants (matching lang-abi/src/ctl.rs)
const ARM_FN = 0;
const ARM_CTL_CORO = 1;
const ARM_CTL_TAIL = 2;
const ARM_CTL_ABORT = 3;
const ARM_CTL_TAIL_DIRECT_0 = 4;
const ARM_CTL_TAIL_DIRECT_1 = 5;
const ARM_CTL_TAIL_DIRECT_2 = 6;
const MAX_FRAMES = 50000;
const CONSOLE_GLOBAL = globalThis;
export function createFiber() {
    return {
        callStack: [],
        handlerStack: [],
        detachedHandlers: [],
        unwindState: UNWIND_NONE,
        panicMessage: null,
        panicTrace: null,
        exitCode: 0,
        ctlAbortTarget: null,
        suspendedUnwinds: [],
        activeDrafts: new Map(),
        activeCancel: null,
        onCancelResolve: null,
        cancelled: false,
        simCtx: null,
        simRunnable: false,
    };
}
// @ril-section: CONC
function createChildFiber(rt) {
    const child = createFiber();
    child.simCtx = rt.conc.mode.simCtx;
    const parentStack = rt.activeFiber.handlerStack;
    for (let i = 0; i < parentStack.length; i++) {
        const frame = parentStack[i];
        child.handlerStack.push(frame);
        if (frame.promptId !== 0) {
            child.callStack.push({
                kind: FRAME_CTL_PROMPT,
                promptId: frame.promptId,
                handlerBase: i,
            });
        }
    }
    return child;
}
// @ril-end-section
export function cancelFiber(rt, fiber) {
    if (fiber.cancelled)
        return;
    fiber.cancelled = true;
    // @ril-section: CONC
    const simCtx = fiber.simCtx;
    if (simCtx)
        simCtx.waiters.delete(fiber);
    // @ril-end-section
    const cancel = fiber.activeCancel;
    fiber.activeCancel = null;
    if (cancel) {
        try {
            cancel();
        }
        catch {
            // Ignore secondary cleanup errors during cancellation.
        }
    }
    if (fiber.callStack.length > 0) {
        fiber.unwindState = UNWIND_ABORT;
        drive(rt, null, { u: true, v: undefined }, 0, fiber);
    }
    const finish = fiber.onCancelResolve;
    fiber.onCancelResolve = null;
    if (finish)
        finish();
    // @ril-section: CONC
    simMarkParkedOrDone(fiber);
    // @ril-end-section
}
// @ril-section: CONC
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
        const sctx = w.fiber.simCtx;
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
        const sctx = w.fiber.simCtx;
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
// @ril-end-section
export class RilAbortError extends Error {
    constructor(message) {
        super(message);
        this.name = "RilAbortError";
    }
}
export function createRuntime(options = {}) {
    const rootFiber = createFiber();
    const rt = {
        tagNames: options.tagNames ?? [],
        recordShapes: options.recordShapes ?? [],
        rodata: options.rodata ?? [],
        host: options.host ?? {},
        activeFiber: rootFiber,
        get callStack() {
            return this.activeFiber.callStack;
        },
        get handlerStack() {
            return this.activeFiber.handlerStack;
        },
        get detachedHandlers() {
            return this.activeFiber.detachedHandlers;
        },
        get unwindState() {
            return this.activeFiber.unwindState;
        },
        set unwindState(v) {
            this.activeFiber.unwindState = v;
        },
        get panicMessage() {
            return this.activeFiber.panicMessage;
        },
        set panicMessage(v) {
            this.activeFiber.panicMessage = v;
        },
        get panicTrace() {
            return this.activeFiber.panicTrace;
        },
        set panicTrace(v) {
            this.activeFiber.panicTrace = v;
        },
        get exitCode() {
            return this.activeFiber.exitCode;
        },
        set exitCode(v) {
            this.activeFiber.exitCode = v;
        },
        get ctlAbortTarget() {
            return this.activeFiber.ctlAbortTarget;
        },
        set ctlAbortTarget(v) {
            this.activeFiber.ctlAbortTarget = v;
        },
        get suspendedUnwinds() {
            return this.activeFiber.suspendedUnwinds;
        },
        get activeDrafts() {
            return this.activeFiber.activeDrafts;
        },
        nextPromptId: 1,
        sharedProxies: new WeakMap(),
        // @ril-section: ARENA
        arenas: new Map(),
        arenaFrames: new Map(),
        nextArenaId: 1,
        activeArena: null,
        // @ril-end-section
        // @ril-section: ATOMICS
        atomics: new Map(),
        // @ril-end-section
        // @ril-section: SYS_BUF
        sysBufs: new Map(),
        // @ril-end-section
        // @ril-section: PAR_SYNC
        mutexes: new Map(),
        channels: new Map(),
        sharedCells: new Map(),
        // @ril-end-section
        // @ril-section: CONC
        conc: createConcState(),
        // @ril-end-section
        // @ril-section: ATOMICS | PAR_SYNC | SYS_BUF
        nextSyncId: 1,
        // @ril-end-section
        raise(message) {
            const f = this.activeFiber;
            if (f.unwindState === UNWIND_PANIC ||
                f.suspendedUnwinds.some((s) => s.state === UNWIND_PANIC)) {
                throw new RilAbortError(`double panic during unwind: ${message}`);
            }
            f.unwindState = UNWIND_PANIC;
            f.panicMessage = String(message);
            f.panicTrace = this.formatStackTrace();
        },
        setExit(code) {
            const f = this.activeFiber;
            f.unwindState = UNWIND_EXIT;
            f.exitCode = Number(code);
        },
        enterCleanup() {
            const f = this.activeFiber;
            f.suspendedUnwinds.push({
                state: f.unwindState,
                panicMessage: f.panicMessage,
                panicTrace: f.panicTrace,
                exitCode: f.exitCode,
                ctlAbortTarget: f.ctlAbortTarget,
            });
            f.unwindState = UNWIND_NONE;
            f.panicMessage = null;
            f.panicTrace = null;
            f.ctlAbortTarget = null;
        },
        leaveCleanup() {
            const f = this.activeFiber;
            const prev = f.suspendedUnwinds.pop();
            if (prev && f.unwindState === UNWIND_NONE) {
                f.unwindState = prev.state;
                f.panicMessage = prev.panicMessage;
                f.panicTrace = prev.panicTrace;
                f.exitCode = prev.exitCode;
                f.ctlAbortTarget = prev.ctlAbortTarget;
            }
        },
        saveUnwind() {
            const f = this.activeFiber;
            const saved = {
                state: f.unwindState,
                panicMessage: f.panicMessage,
                panicTrace: f.panicTrace,
                exitCode: f.exitCode,
                ctlAbortTarget: f.ctlAbortTarget,
            };
            f.unwindState = UNWIND_NONE;
            f.panicMessage = null;
            f.panicTrace = null;
            f.ctlAbortTarget = null;
            return saved;
        },
        restoreUnwind(saved) {
            const f = this.activeFiber;
            f.unwindState = saved.state;
            f.panicMessage = saved.panicMessage;
            f.panicTrace = saved.panicTrace;
            f.exitCode = saved.exitCode;
            f.ctlAbortTarget = saved.ctlAbortTarget;
        },
        formatStackTrace() {
            const stack = this.activeFiber.callStack;
            const lines = [];
            for (let i = stack.length - 1; i >= 0; i--) {
                const f = stack[i];
                if (f.kind === FRAME_FN && f.name) {
                    const loc = f.loc ? ` (${f.loc})` : "";
                    lines.push(`  at ${f.name}${loc}`);
                }
            }
            return lines.join("\n");
        },
    };
    return rt;
}
function findHandler(rt, opId) {
    const key = Number(opId);
    for (let i = rt.handlerStack.length - 1; i >= 0; i--) {
        const frame = rt.handlerStack[i];
        const arm = frame.arms.get(key);
        if (arm)
            return { idx: i, frame, arm };
    }
    return null;
}
function decodeArmEntries(rawEntries) {
    const arr = $unwrapDraft(rawEntries);
    const arms = new Map();
    if (!$isRilObj(arr) || arr.k !== K_ARR)
        return arms;
    const e = arr.e;
    for (let i = 0; i + 2 < e.length; i += 3) {
        const opId = Number(e[i]);
        const kindRaw = e[i + 1];
        const fnClo = e[i + 2];
        const kind = typeof kindRaw === "boolean" ? (kindRaw ? ARM_CTL_CORO : ARM_FN) : Number(kindRaw);
        arms.set(opId, { kind, closure: fnClo });
    }
    return arms;
}
// @ril-section: CTL
function shiftPromptBases(callFrames, newBase) {
    const first = callFrames[0];
    if (!first || first.kind !== FRAME_CTL_PROMPT)
        return;
    const delta = newBase - first.handlerBase;
    if (delta === 0)
        return;
    for (const frame of callFrames) {
        if (frame.kind === FRAME_CTL_PROMPT)
            frame.handlerBase += delta;
    }
}
// @ril-end-section
function isAwaitSignal(v) {
    return v !== null && typeof v === "object" && "$rilAwait" in v && v.$rilAwait;
}
// --- Core synchronous/async trampoline driver ---
export function drive(rt, onAwait, initialInput = { u: false, v: undefined }, stopDepth = 0, fiber = rt.activeFiber) {
    const prevFiber = rt.activeFiber;
    rt.activeFiber = fiber;
    try {
        let input = initialInput;
        while (fiber.callStack.length > stopDepth) {
            if (fiber.callStack.length > MAX_FRAMES) {
                throw new RilAbortError("Ril call stack limit exceeded (@abort)");
            }
            const top = fiber.callStack[fiber.callStack.length - 1];
            if (top.kind !== FRAME_FN) {
                fiber.callStack.pop();
                if (top.kind === FRAME_LEAVE_FN_HANDLER) {
                    if (top.saved.length > 0)
                        fiber.handlerStack.push(...top.saved);
                    continue;
                }
                if (top.kind === FRAME_CLEANUP_GUARD) {
                    rt.leaveCleanup();
                    continue;
                }
                if (top.kind === FRAME_UNWIND_STOP) {
                    if (input.u && fiber.unwindState === UNWIND_ABORT) {
                        fiber.unwindState = UNWIND_NONE;
                        input = { u: false, v: $UNIT };
                    }
                    continue;
                }
                if (top.kind === FRAME_CTL_PROMPT) {
                    while (fiber.handlerStack.length > top.handlerBase) {
                        fiber.handlerStack.pop();
                    }
                    if (input.u &&
                        fiber.unwindState === UNWIND_CTL_ABORT &&
                        fiber.ctlAbortTarget &&
                        fiber.ctlAbortTarget.promptId === top.promptId) {
                        const { closure, packedArgs } = fiber.ctlAbortTarget;
                        fiber.unwindState = UNWIND_NONE;
                        fiber.ctlAbortTarget = null;
                        fiber.callStack.push({
                            kind: FRAME_FN,
                            gen: closure.fn(rt, closure.env, packedArgs, $UNIT),
                            name: closure.fn.$rilName ?? "ctl_abort_arm",
                            loc: closure.fn.$rilLoc ?? null,
                        });
                        input = { u: false, v: undefined };
                    }
                    continue;
                }
                continue;
            }
            const step = top.gen.next(input);
            if (step.done) {
                fiber.callStack.pop();
                if (step.value === $UNWIND_PROPAGATE || fiber.unwindState !== UNWIND_NONE) {
                    input = { u: true, v: undefined };
                }
                else {
                    input = { u: false, v: step.value };
                }
                continue;
            }
            const cmd = step.value;
            if (cmd.cleanup) {
                rt.enterCleanup();
                fiber.callStack.push({ kind: FRAME_CLEANUP_GUARD });
            }
            switch (cmd.op) {
                case OP_CALL: {
                    const fn = cmd.fn;
                    fiber.callStack.push({
                        kind: FRAME_FN,
                        gen: fn(rt, cmd.env, ...cmd.args),
                        name: fn.$rilName ?? fn.name,
                        loc: fn.$rilLoc ?? null,
                    });
                    input = { u: false, v: undefined };
                    break;
                }
                case OP_CALL_CLOSURE: {
                    const clo = $unwrapDraft(cmd.closure);
                    if (!$isRilObj(clo) || clo.k !== K_CLO) {
                        rt.raise("attempted to call non-closure value");
                        input = { u: true, v: undefined };
                        break;
                    }
                    fiber.callStack.push({
                        kind: FRAME_FN,
                        gen: clo.fn(rt, clo.env, ...cmd.args),
                        name: clo.fn.$rilName ?? clo.fn.name,
                        loc: clo.fn.$rilLoc ?? null,
                    });
                    input = { u: false, v: undefined };
                    break;
                }
                case OP_CALL_FN_HANDLER: {
                    const found = findHandler(rt, cmd.opId);
                    if (!found) {
                        rt.raise(`unhandled fn effect op ${String(cmd.opId)}`);
                        input = { u: true, v: undefined };
                        break;
                    }
                    const detached = fiber.handlerStack.splice(found.idx);
                    fiber.callStack.push({ kind: FRAME_LEAVE_FN_HANDLER, saved: detached });
                    const clo = found.arm.closure;
                    fiber.callStack.push({
                        kind: FRAME_FN,
                        gen: clo.fn(rt, clo.env, ...cmd.args),
                        name: clo.fn.$rilName ?? "fn_handler",
                        loc: clo.fn.$rilLoc ?? null,
                    });
                    input = { u: false, v: undefined };
                    break;
                }
                // @ril-section: CTL
                case OP_WITH_CTL: {
                    const promptId = rt.nextPromptId++;
                    const arms = decodeArmEntries(cmd.entries);
                    const handlerBase = fiber.handlerStack.length;
                    fiber.handlerStack.push({ promptId, arms });
                    fiber.callStack.push({ kind: FRAME_CTL_PROMPT, promptId, handlerBase });
                    const body = $unwrapDraft(cmd.body);
                    fiber.callStack.push({
                        kind: FRAME_FN,
                        gen: body.fn(rt, body.env),
                        name: body.fn.$rilName ?? "with_ctl_body",
                        loc: body.fn.$rilLoc ?? null,
                    });
                    input = { u: false, v: undefined };
                    break;
                }
                case OP_PERFORM_CTL: {
                    const found = findHandler(rt, cmd.opId);
                    if (!found) {
                        rt.raise(`unhandled ctl effect op ${String(cmd.opId)}`);
                        input = { u: true, v: undefined };
                        break;
                    }
                    const { idx, frame, arm } = found;
                    const clo = arm.closure;
                    const rawArgs = cmd.args;
                    const packArgs = () => {
                        if (cmd.packed)
                            return rawArgs[0] ?? $UNIT;
                        if (rawArgs.length === 0)
                            return $UNIT;
                        return $mkTup(rawArgs);
                    };
                    if (arm.kind === ARM_CTL_TAIL_DIRECT_0) {
                        const detached = fiber.handlerStack.splice(idx);
                        fiber.callStack.push({ kind: FRAME_LEAVE_FN_HANDLER, saved: detached });
                        fiber.callStack.push({
                            kind: FRAME_FN,
                            gen: clo.fn(rt, clo.env, $UNIT),
                            name: "ctl_tail0",
                            loc: null,
                        });
                        input = { u: false, v: undefined };
                    }
                    else if (arm.kind === ARM_CTL_TAIL_DIRECT_1) {
                        const detached = fiber.handlerStack.splice(idx);
                        fiber.callStack.push({ kind: FRAME_LEAVE_FN_HANDLER, saved: detached });
                        fiber.callStack.push({
                            kind: FRAME_FN,
                            gen: clo.fn(rt, clo.env, rawArgs[0], $UNIT),
                            name: "ctl_tail1",
                            loc: null,
                        });
                        input = { u: false, v: undefined };
                    }
                    else if (arm.kind === ARM_CTL_TAIL_DIRECT_2) {
                        const detached = fiber.handlerStack.splice(idx);
                        fiber.callStack.push({ kind: FRAME_LEAVE_FN_HANDLER, saved: detached });
                        fiber.callStack.push({
                            kind: FRAME_FN,
                            gen: clo.fn(rt, clo.env, rawArgs[0], rawArgs[1], $UNIT),
                            name: "ctl_tail2",
                            loc: null,
                        });
                        input = { u: false, v: undefined };
                    }
                    else if (arm.kind === ARM_CTL_TAIL) {
                        const detached = fiber.handlerStack.splice(idx);
                        fiber.callStack.push({ kind: FRAME_LEAVE_FN_HANDLER, saved: detached });
                        fiber.callStack.push({
                            kind: FRAME_FN,
                            gen: clo.fn(rt, clo.env, packArgs(), $UNIT),
                            name: "ctl_tail",
                            loc: null,
                        });
                        input = { u: false, v: undefined };
                    }
                    else if (arm.kind === ARM_CTL_ABORT) {
                        fiber.unwindState = UNWIND_CTL_ABORT;
                        fiber.ctlAbortTarget = {
                            promptId: frame.promptId,
                            closure: clo,
                            packedArgs: packArgs(),
                        };
                        input = { u: true, v: undefined };
                    }
                    else {
                        let promptCallIdx = -1;
                        for (let j = fiber.callStack.length - 1; j >= 0; j--) {
                            const cf = fiber.callStack[j];
                            if (cf.kind === FRAME_CTL_PROMPT && cf.promptId === frame.promptId) {
                                promptCallIdx = j;
                                break;
                            }
                        }
                        if (promptCallIdx < 0) {
                            rt.raise("internal error: missing ctl prompt frame");
                            input = { u: true, v: undefined };
                            break;
                        }
                        const capturedCalls = fiber.callStack.splice(promptCallIdx);
                        const capturedHandlers = fiber.handlerStack.splice(idx);
                        const k = $mkCtl(capturedCalls, capturedHandlers, frame.promptId);
                        fiber.callStack.push({
                            kind: FRAME_FN,
                            gen: clo.fn(rt, clo.env, packArgs(), k),
                            name: clo.fn.$rilName ?? "ctl_coro_arm",
                            loc: clo.fn.$rilLoc ?? null,
                        });
                        input = { u: false, v: undefined };
                    }
                    break;
                }
                case OP_RESUME_CTL: {
                    const k = $unwrapDraft(cmd.k);
                    if (!$isRilObj(k) || k.k !== K_CTL || k.consumed) {
                        rt.raise("continuation already consumed");
                        input = { u: true, v: undefined };
                        break;
                    }
                    k.consumed = true;
                    shiftPromptBases(k.callFrames, fiber.handlerStack.length);
                    fiber.handlerStack.push(...k.handlerFrames);
                    fiber.callStack.push(...k.callFrames);
                    input = { u: false, v: cmd.val };
                    break;
                }
                case OP_ABORT_CTL: {
                    const k = $unwrapDraft(cmd.k);
                    if (!$isRilObj(k) || k.k !== K_CTL || k.consumed) {
                        rt.raise("continuation already consumed");
                        input = { u: true, v: undefined };
                        break;
                    }
                    k.consumed = true;
                    shiftPromptBases(k.callFrames, fiber.handlerStack.length);
                    fiber.callStack.push({ kind: FRAME_UNWIND_STOP });
                    fiber.handlerStack.push(...k.handlerFrames);
                    fiber.callStack.push(...k.callFrames);
                    fiber.unwindState = UNWIND_ABORT;
                    input = { u: true, v: undefined };
                    break;
                }
                // @ril-end-section
                case OP_AWAIT: {
                    if (!onAwait) {
                        rt.raise("async operation attempted inside synchronous execution");
                        input = { u: true, v: undefined };
                        break;
                    }
                    return onAwait(cmd.promise, cmd.onResolve, cmd.onReject);
                }
                case OP_FOREIGN: {
                    const res = cmd.invoke(rt, ...cmd.args);
                    if (isAwaitSignal(res)) {
                        if (!onAwait) {
                            rt.raise("async foreign call attempted inside synchronous execution");
                            input = { u: true, v: undefined };
                            break;
                        }
                        return onAwait(res.promise, res.onResolve, res.onReject, res.cancel);
                    }
                    input = { u: fiber.unwindState !== UNWIND_NONE, v: res };
                    break;
                }
                default:
                    rt.raise(`unknown trampoline op ${String(cmd.op)}`);
                    input = { u: true, v: undefined };
            }
        }
        return input;
    }
    finally {
        rt.activeFiber = prevFiber;
    }
}
export function runSync(rt, fn, env, args, fiber = createFiber()) {
    const stopDepth = fiber.callStack.length;
    fiber.callStack.push({
        kind: FRAME_FN,
        gen: fn(rt, env, ...args),
        name: fn.$rilName ?? fn.name,
        loc: fn.$rilLoc ?? null,
    });
    const res = drive(rt, null, { u: false, v: undefined }, stopDepth, fiber);
    return "$suspended" in res ? $UNIT : (res.v ?? $UNIT);
}
export function runAsync(rt, fn, env, args, fiber = createFiber(), stopDepth = fiber.callStack.length, onSettled) {
    fiber.callStack.push({
        kind: FRAME_FN,
        gen: fn(rt, env, ...args),
        name: fn.$rilName ?? fn.name,
        loc: fn.$rilLoc ?? null,
    });
    return new Promise((resolve, reject) => {
        let settled = false;
        const finishOk = (v) => {
            if (settled)
                return;
            settled = true;
            fiber.onCancelResolve = null;
            if (onSettled)
                onSettled(v);
            // @ril-section: CONC
            simMarkParkedOrDone(fiber);
            // @ril-end-section
            resolve(v);
        };
        const finishErr = (e) => {
            if (settled)
                return;
            settled = true;
            fiber.onCancelResolve = null;
            if (onSettled)
                onSettled($UNIT);
            // @ril-section: CONC
            simMarkParkedOrDone(fiber);
            // @ril-end-section
            reject(e);
        };
        fiber.onCancelResolve = () => finishOk($UNIT);
        function pump(nextInput) {
            if (fiber.cancelled) {
                finishOk($UNIT);
                return;
            }
            // @ril-section: CONC
            simMarkRunnable(fiber, fiber.simCtx);
            // @ril-end-section
            try {
                const res = drive(rt, (promise, onResolve, onReject, cancel) => {
                    fiber.activeCancel = cancel ?? null;
                    // @ril-section: CONC
                    simMarkParkedOrDone(fiber);
                    // @ril-end-section
                    Promise.resolve(promise).then((raw) => {
                        fiber.activeCancel = null;
                        if (fiber.cancelled) {
                            finishOk($UNIT);
                            return;
                        }
                        // @ril-section: CONC
                        simMarkRunnable(fiber, fiber.simCtx);
                        // @ril-end-section
                        try {
                            const prevFiber = rt.activeFiber;
                            rt.activeFiber = fiber;
                            let v;
                            try {
                                v = onResolve ? onResolve(raw) : raw;
                            }
                            finally {
                                rt.activeFiber = prevFiber;
                            }
                            pump({ u: fiber.unwindState !== UNWIND_NONE, v });
                        }
                        catch (e) {
                            finishErr(e);
                        }
                    }, (err) => {
                        fiber.activeCancel = null;
                        if (fiber.cancelled) {
                            finishOk($UNIT);
                            return;
                        }
                        // @ril-section: CONC
                        simMarkRunnable(fiber, fiber.simCtx);
                        // @ril-end-section
                        try {
                            const prevFiber = rt.activeFiber;
                            rt.activeFiber = fiber;
                            let v;
                            try {
                                if (onReject) {
                                    v = onReject(err);
                                }
                                else {
                                    rt.raise(String(err));
                                    v = $UNIT;
                                }
                            }
                            finally {
                                rt.activeFiber = prevFiber;
                            }
                            pump({ u: fiber.unwindState !== UNWIND_NONE, v });
                        }
                        catch (e) {
                            finishErr(e);
                        }
                    });
                    return { $suspended: true };
                }, nextInput, stopDepth, fiber);
                if ("$suspended" in res)
                    return;
                finishOk(res.v ?? $UNIT);
            }
            catch (e) {
                finishErr(e);
            }
        }
        pump({ u: false, v: undefined });
    });
}
// @ril-section: STR_BYTES
// --- Helpers for String & Bytes runtime ops ---
const UNICODE_WS_START = /^[\t-\r \x85\xA0\u1680\u2000-\u200A\u2028\u2029\u202F\u205F\u3000]+/;
const UNICODE_WS_END = /[\t-\r \x85\xA0\u1680\u2000-\u200A\u2028\u2029\u202F\u205F\u3000]+$/;
const HEX_DIGITS = "0123456789abcdef";
function utf16ToScalarOffset(rs, utf16Idx) {
    const cps = $codePoints(rs);
    if (cps.length === rs.s.length)
        return utf16Idx;
    let scalars = 0;
    for (let i = 0; i < utf16Idx;) {
        const code = rs.s.codePointAt(i);
        i += code > 0xffff ? 2 : 1;
        scalars++;
    }
    return scalars;
}
// @ril-end-section
export const $ops = {
    $UNIT,
    $NONE,
    $some,
    $ok,
    $err,
    $mkStr,
    $mkBytes,
    $mkRec,
    $mkTup,
    $mkArr,
    $mkMap,
    $mkSum,
    $mkClo,
    $unitTag,
    // @ril-section: DERIVE
    $draftBegin,
    $draftRead,
    $draftCommit,
    $draftAbort,
    // @ril-end-section
    // @ril-section: COLLECTIONS
    $clone,
    // @ril-end-section
    $eq,
    $cmp,
    $text,
    $inspectStr,
    $inspectTyped,
    // @ril-section: MATH_FMT
    $mathRound,
    $parseF64,
    // @ril-end-section
    // @ril-section: STR_BYTES
    $encodeUtf8,
    $decodeUtf8,
    // @ril-end-section
    $intShl,
    $intShr,
    $intDiv,
    $intRem,
    panic(rt, msg) {
        const s = $unwrapDraft(msg);
        rt.raise($isRilObj(s) && s.k === K_STR ? s.s : String(s));
        return $UNIT;
    },
    panicTake(rt) {
        if (rt.unwindState !== UNWIND_PANIC) {
            return $UNIT;
        }
        const msg = rt.panicMessage ?? "panic";
        rt.unwindState = UNWIND_NONE;
        rt.panicMessage = null;
        rt.panicTrace = null;
        return $mkStr(msg);
    },
    // @ril-section: ARENA
    sysArenaNew(rt, cap) {
        const n = Number(cap);
        if (!Number.isFinite(n) || n <= 0)
            return 0n;
        const id = rt.nextArenaId++;
        rt.arenas.set(id, { id, cap: Math.max(64, n), used: 0, fixed: false });
        return BigInt(id);
    },
    sysArenaUsed(rt, handle) {
        const a = rt.arenas.get(Number(handle));
        return a ? BigInt(a.used) : 0n;
    },
    sysArenaCap(rt, handle) {
        const a = rt.arenas.get(Number(handle));
        return a ? BigInt(a.cap) : 0n;
    },
    sysArenaFree(rt, handle) {
        rt.arenas.delete(Number(handle));
        return $UNIT;
    },
    arenaScopeEnter(rt, handle) {
        const arena = rt.arenas.get(Number(handle));
        if (!arena) {
            rt.unwindState = UNWIND_OOM;
            return 0n;
        }
        const fid = rt.nextArenaId++;
        rt.arenaFrames.set(fid, {
            prevActive: rt.activeArena,
            arena,
            savedUsed: arena.used,
            freeOnAbort: false,
        });
        rt.activeArena = arena;
        return BigInt(fid);
    },
    arenaFixedEnter(rt, backing) {
        const b = $unwrapDraft(backing);
        const cap = $isRilObj(b) && b.k === K_ARR ? b.e.length : 0;
        const id = rt.nextArenaId++;
        const arena = { id, cap, used: 0, fixed: true };
        rt.arenas.set(id, arena);
        const fid = rt.nextArenaId++;
        rt.arenaFrames.set(fid, {
            prevActive: rt.activeArena,
            arena,
            savedUsed: 0,
            freeOnAbort: true,
        });
        rt.activeArena = arena;
        return BigInt(fid);
    },
    arenaScopedEnter(rt, cap) {
        const n = Number(cap);
        if (!Number.isFinite(n) || n <= 0) {
            rt.unwindState = UNWIND_OOM;
            return 0n;
        }
        const id = rt.nextArenaId++;
        const arena = { id, cap: Math.max(64, n), used: 0, fixed: false };
        rt.arenas.set(id, arena);
        const fid = rt.nextArenaId++;
        rt.arenaFrames.set(fid, {
            prevActive: rt.activeArena,
            arena,
            savedUsed: 0,
            freeOnAbort: true,
        });
        rt.activeArena = arena;
        return BigInt(fid);
    },
    arenaScopeAbort(rt, token) {
        const fid = Number(token);
        const frame = rt.arenaFrames.get(fid);
        if (frame) {
            rt.arenaFrames.delete(fid);
            rt.activeArena = frame.prevActive;
            frame.arena.used = frame.savedUsed;
            if (frame.freeOnAbort) {
                rt.arenas.delete(frame.arena.id);
            }
        }
        return $UNIT;
    },
    arenaScopeExit(rt, token, retVal) {
        $ops.arenaScopeAbort(rt, token);
        return retVal;
    },
    arenaCurrent(rt) {
        return rt.activeArena ? BigInt(rt.activeArena.id) : 0n;
    },
    arenaInRegionEnter(rt, token) {
        const prev = rt.activeArena ? BigInt(rt.activeArena.id) : 0n;
        const id = Number(token);
        rt.activeArena = id === 0 ? null : (rt.arenas.get(id) ?? null);
        return prev;
    },
    arenaInRegionExit(rt, savedPrev) {
        const id = Number(savedPrev);
        rt.activeArena = id === 0 ? null : (rt.arenas.get(id) ?? null);
        return $UNIT;
    },
    arenaTakeOom(rt) {
        if (rt.unwindState === UNWIND_OOM) {
            rt.unwindState = UNWIND_NONE;
            return true;
        }
        return false;
    },
    arenaArrayNew(rt, cap, elemSize) {
        const n = Math.max(0, Number(cap));
        if (!chargeArena(rt, rt.activeArena, 40 + n * elemSize)) {
            return $UNIT;
        }
        const arr = $mkArr([]);
        if (rt.activeArena) {
            ARENA_OWNER_MAP.set(arr, { arena: rt.activeArena, elemSize });
        }
        return arr;
    },
    arenaRawArrayNew(rt, elemKind, cap) {
        return $ops.arenaArrayNew(rt, cap, packedElemSize(Number(elemKind)));
    },
    arenaRecordNew(rt, shape, len) {
        const n = Math.max(0, Number(len));
        if (!chargeArena(rt, rt.activeArena, 24 + n * 8)) {
            return $UNIT;
        }
        return $ops.recordNew(rt, shape, len);
    },
    arenaTupleNew(rt, len) {
        const n = Math.max(0, Number(len));
        if (!chargeArena(rt, rt.activeArena, 24 + n * 8)) {
            return $UNIT;
        }
        return $ops.tupleNew(rt, len);
    },
    arenaTagNew(rt, tagId, len) {
        const n = Math.max(0, Number(len));
        if (n > 0 && !chargeArena(rt, rt.activeArena, 24 + n * 8)) {
            return $UNIT;
        }
        return $ops.tagNNew(rt, tagId, len);
    },
    // @ril-end-section
    // @ril-section: COLLECTIONS
    len(rt, val) {
        const v = $unwrapDraft(val);
        if (!$isRilObj(v)) {
            rt.raise("len expects collection, str, or bytes");
            return 0n;
        }
        switch (v.k) {
            case K_STR:
                return BigInt($codePoints(v).length);
            case K_BYTES:
                return BigInt(v.b.length);
            case K_ARR:
                return BigInt(v.e.length);
            case K_TUP:
                return BigInt(v.f.length);
            case K_MAP:
                return BigInt(v.e.length);
            default:
                rt.raise("unsupported len target");
                return 0n;
        }
    },
    // @ril-end-section
    // @ril-section: STR_BYTES
    concat(_rt, a, b) {
        return $mkStr($unwrapDraft(a).s + $unwrapDraft(b).s);
    },
    concatMany(_rt, arr) {
        const a = $unwrapDraft(arr);
        return $mkStr(a.e.map((x) => $unwrapDraft(x).s).join(""));
    },
    strStartsWith(_rt, s, p) {
        return $unwrapDraft(s).s.startsWith($unwrapDraft(p).s);
    },
    strEndsWith(_rt, s, p) {
        return $unwrapDraft(s).s.endsWith($unwrapDraft(p).s);
    },
    strContains(_rt, s, n) {
        return $unwrapDraft(s).s.includes($unwrapDraft(n).s);
    },
    strIndexOf(_rt, s, n) {
        const rs = $unwrapDraft(s);
        const ns = $unwrapDraft(n).s;
        const u = rs.s.indexOf(ns);
        if (u < 0)
            return $NONE;
        return $some(BigInt(utf16ToScalarOffset(rs, u)));
    },
    strLastIndexOf(_rt, s, n) {
        const rs = $unwrapDraft(s);
        const ns = $unwrapDraft(n).s;
        if (ns.length === 0)
            return $some(BigInt($codePoints(rs).length));
        const u = rs.s.lastIndexOf(ns);
        if (u < 0)
            return $NONE;
        return $some(BigInt(utf16ToScalarOffset(rs, u)));
    },
    strTrim(_rt, s) {
        const raw = $unwrapDraft(s).s;
        const t = raw.replace(UNICODE_WS_START, "").replace(UNICODE_WS_END, "");
        return t.length === raw.length ? $unwrapDraft(s) : $mkStr(t);
    },
    strTrimStart(_rt, s) {
        const raw = $unwrapDraft(s).s;
        const t = raw.replace(UNICODE_WS_START, "");
        return t.length === raw.length ? $unwrapDraft(s) : $mkStr(t);
    },
    strTrimEnd(_rt, s) {
        const raw = $unwrapDraft(s).s;
        const t = raw.replace(UNICODE_WS_END, "");
        return t.length === raw.length ? $unwrapDraft(s) : $mkStr(t);
    },
    strSplit(_rt, s, sep) {
        const raw = $unwrapDraft(s).s;
        const delim = $unwrapDraft(sep).s;
        if (delim.length === 0) {
            const out = [$mkStr("")];
            for (const ch of raw)
                out.push($mkStr(ch));
            out.push($mkStr(""));
            return $mkArr(out);
        }
        return $mkArr(raw.split(delim).map($mkStr));
    },
    strReplace(_rt, s, from, to) {
        const raw = $unwrapDraft(s).s;
        const needle = $unwrapDraft(from).s;
        const repl = $unwrapDraft(to).s;
        if (needle.length === 0) {
            return $mkStr(["", ...Array.from(raw), ""].join(repl));
        }
        return $mkStr(raw.split(needle).join(repl));
    },
    strJoin(_rt, arr, sep) {
        const a = $unwrapDraft(arr);
        const delim = $unwrapDraft(sep).s;
        return $mkStr(a.e.map((x) => $unwrapDraft(x).s).join(delim));
    },
    strRepeat(rt, s, count) {
        const rs = $unwrapDraft(s);
        const n = Number(count);
        if (!Number.isSafeInteger(n) || n < 0) {
            rt.raise("String::repeat count out of range");
            return $mkStr("");
        }
        if (n === 0 || rs.s.length === 0)
            return $mkStr("");
        if (n === 1)
            return rs;
        return $mkStr(rs.s.repeat(n));
    },
    strToAsciiLower(_rt, s) {
        const raw = $unwrapDraft(s).s;
        return $mkStr(raw.replace(/[A-Z]/g, (c) => c.toLowerCase()));
    },
    strToAsciiUpper(_rt, s) {
        const raw = $unwrapDraft(s).s;
        return $mkStr(raw.replace(/[a-z]/g, (c) => c.toUpperCase()));
    },
    strScalars(_rt, s) {
        const cps = $codePoints($unwrapDraft(s));
        return $mkArr(cps.map((cp) => BigInt(cp)));
    },
    strFromScalars(_rt, arr) {
        const a = $unwrapDraft(arr);
        const parts = [];
        for (let i = 0; i < a.e.length; i++) {
            const cp = a.e[i];
            if (typeof cp !== "bigint" || cp < 0n || cp > 0x10ffffn || (cp >= 0xd800n && cp <= 0xdfffn)) {
                return $NONE;
            }
            parts.push(String.fromCodePoint(Number(cp)));
        }
        return $some($mkStr(parts.join("")));
    },
    strAt(rt, s, i) {
        const cps = $codePoints($unwrapDraft(s));
        const idx = Number(i);
        if (idx < 0 || idx >= cps.length) {
            rt.raise(`string scalar index ${idx} out of bounds (len ${cps.length})`);
            return 0n;
        }
        return BigInt(cps[idx]);
    },
    bytesFromArray(_rt, arr) {
        const a = $unwrapDraft(arr);
        const out = new Uint8Array(a.e.length);
        for (let i = 0; i < a.e.length; i++) {
            const b = a.e[i];
            if (typeof b !== "bigint" || b < 0n || b > 255n)
                return $NONE;
            out[i] = Number(b);
        }
        return $some($mkBytes(out));
    },
    bytesConcatAll(_rt, arr) {
        const a = $unwrapDraft(arr);
        let total = 0;
        for (let i = 0; i < a.e.length; i++) {
            total += $unwrapDraft(a.e[i]).b.length;
        }
        const out = new Uint8Array(total);
        let pos = 0;
        for (let i = 0; i < a.e.length; i++) {
            const chunk = $unwrapDraft(a.e[i]).b;
            out.set(chunk, pos);
            pos += chunk.length;
        }
        return $mkBytes(out);
    },
    bytesSliceUtf8(_rt, data, lo, hi) {
        const hay = $unwrapDraft(data).b;
        const start = Number(lo);
        const end = Number(hi);
        if (!Number.isSafeInteger(start) ||
            !Number.isSafeInteger(end) ||
            start < 0 ||
            start > end ||
            end > hay.length) {
            return $mkStr("");
        }
        const decoded = $decodeUtf8($mkBytes(hay.subarray(start, end)));
        return decoded.f.length === 1 ? decoded.f[0] : $mkStr("");
    },
    bytesToHex(_rt, data) {
        const raw = $unwrapDraft(data).b;
        let out = "";
        for (let i = 0; i < raw.length; i++) {
            const b = raw[i];
            out += HEX_DIGITS[b >> 4] + HEX_DIGITS[b & 0xf];
        }
        return $mkStr(out);
    },
    bytesFromHex(_rt, hex) {
        const raw = $unwrapDraft(hex).s;
        const out = [];
        let hi = -1;
        for (let i = 0; i < raw.length; i++) {
            const c = raw.charCodeAt(i);
            if (c === 0x20 || (c >= 0x09 && c <= 0x0d))
                continue;
            let v = -1;
            if (c >= 0x30 && c <= 0x39)
                v = c - 0x30;
            else if (c >= 0x41 && c <= 0x46)
                v = c - 0x41 + 10;
            else if (c >= 0x61 && c <= 0x66)
                v = c - 0x61 + 10;
            else
                return $NONE;
            if (hi < 0)
                hi = v;
            else {
                out.push((hi << 4) | v);
                hi = -1;
            }
        }
        if (hi >= 0)
            return $NONE;
        return $some($mkBytes(new Uint8Array(out)));
    },
    // @ril-end-section
    // @ril-section: MATH_FMT
    parseIntRadix(rt, text, radix) {
        const r = Number(radix);
        if (!Number.isSafeInteger(r) || r < 2 || r > 36) {
            rt.raise("Numeric::parse_int_radix invalid radix");
            return $NONE;
        }
        const raw = $unwrapDraft(text).s;
        if (raw.length === 0)
            return $NONE;
        let idx = 0;
        let neg = false;
        const first = raw.charCodeAt(0);
        if (first === 0x2d) {
            neg = true;
            idx = 1;
        }
        else if (first === 0x2b) {
            idx = 1;
        }
        if (idx >= raw.length)
            return $NONE;
        let acc = 0n;
        while (idx < raw.length) {
            let chunk = 0;
            let mult = 1;
            const end = Math.min(raw.length, idx + 9);
            for (; idx < end; idx++) {
                const c = raw.charCodeAt(idx);
                let d = -1;
                if (c >= 0x30 && c <= 0x39)
                    d = c - 0x30;
                else if (c >= 0x41 && c <= 0x5a)
                    d = c - 0x41 + 10;
                else if (c >= 0x61 && c <= 0x7a)
                    d = c - 0x61 + 10;
                if (d < 0 || d >= r)
                    return $NONE;
                chunk = chunk * r + d;
                mult *= r;
            }
            acc = acc * BigInt(mult) + BigInt(chunk);
        }
        return $some(neg ? -acc : acc);
    },
    formatIntRadix(rt, value, radix) {
        const r = Number(radix);
        if (!Number.isSafeInteger(r) || r < 2 || r > 36) {
            rt.raise("Numeric::format_int_radix invalid radix");
            return $mkStr("");
        }
        return $mkStr(value.toString(r));
    },
    // @ril-end-section
    // @ril-section: COLLECTIONS
    arrayGet(rt, arr, idx) {
        const a = $unwrapDraft(arr);
        const i = Number(idx);
        if (i < 0 || i >= a.e.length) {
            rt.raise(`array index ${i} out of bounds (len ${a.e.length})`);
            return $UNIT;
        }
        return $draftChild(rt, arr, i, a.e[i]);
    },
    arraySet(rt, arr, idx, val) {
        const a = $unwrapDraft(arr);
        const i = Number(idx);
        if (i < 0 || i >= a.e.length) {
            rt.raise(`array index ${i} out of bounds (len ${a.e.length})`);
            return $UNIT;
        }
        a.e[i] = $draftInsert(rt, arr, val);
        return $UNIT;
    },
    arrayPush(rt, arr, val) {
        const a = $unwrapDraft(arr);
        // @ril-section: ARENA
        const owned = ARENA_OWNER_MAP.get(a);
        if (owned && !chargeArena(rt, owned.arena, owned.elemSize)) {
            return $UNIT;
        }
        // @ril-end-section
        a.e.push($draftInsert(rt, arr, val));
        return $UNIT;
    },
    arrayPop(_rt, arr) {
        const a = $unwrapDraft(arr);
        return a.e.length === 0 ? $NONE : $some(a.e.pop());
    },
    arraySwap(rt, arr, i, j) {
        const a = $unwrapDraft(arr);
        const ia = Number(i);
        const ib = Number(j);
        if (ia < 0 || ia >= a.e.length || ib < 0 || ib >= a.e.length) {
            rt.raise("array swap index out of bounds");
            return $UNIT;
        }
        const tmp = a.e[ia];
        a.e[ia] = a.e[ib];
        a.e[ib] = tmp;
        return $UNIT;
    },
    arrayReverse(_rt, arr) {
        const a = $unwrapDraft(arr);
        a.e.reverse();
        return $UNIT;
    },
    arraySort(rt, arr) {
        const a = $unwrapDraft(arr);
        if (a.e.length <= 1)
            return $UNIT;
        a.e.sort((x, y) => {
            if (typeof x === "number" && typeof y === "number") {
                const xn = Number.isNaN(x);
                const yn = Number.isNaN(y);
                if (xn && yn)
                    return 0;
                if (xn)
                    return 1;
                if (yn)
                    return -1;
                return x < y ? -1 : x > y ? 1 : 0;
            }
            const c = $cmp(rt, x, y);
            return Number.isNaN(c) ? 0 : c;
        });
        return $UNIT;
    },
    recordGet(rt, rec, idx) {
        const r = $unwrapDraft(rec);
        const i = Number(idx);
        return $draftChild(rt, rec, i, r.f[i]);
    },
    recordSet(rt, rec, idx, val) {
        const r = $unwrapDraft(rec);
        r.f[Number(idx)] = $draftInsert(rt, rec, val);
        return $UNIT;
    },
    mapReplace(rt, m, k, v) {
        const map = $unwrapDraft(m);
        const ins = $draftInsert(rt, m, v);
        for (const entry of map.e) {
            if ($eq(rt, entry[0], k)) {
                const old = entry[1];
                entry[1] = ins;
                return $some(old);
            }
        }
        map.e.push([k, ins]);
        return $NONE;
    },
    mapRemove(rt, m, k) {
        const map = $unwrapDraft(m);
        const idx = map.e.findIndex(([k2]) => $eq(rt, k2, k));
        if (idx < 0)
            return $NONE;
        const removed = map.e.splice(idx, 1)[0];
        return removed ? $some(removed[1]) : $NONE;
    },
    mapPopEntry(_rt, m) {
        const map = $unwrapDraft(m);
        const popped = map.e.pop();
        if (!popped)
            return $NONE;
        return $some($mkTup([popped[0], popped[1]]));
    },
    mapContains(rt, m, k) {
        const map = $unwrapDraft(m);
        return map.e.some(([k2]) => $eq(rt, k2, k));
    },
    mapKeys(_rt, m) {
        const map = $unwrapDraft(m);
        return $mkArr(map.e.map(([k]) => k));
    },
    mapEntries(_rt, m) {
        const map = $unwrapDraft(m);
        return $mkArr(map.e.map(([k, v]) => $mkTup([k, v])));
    },
    mapKeyAt(rt, m, pos) {
        const map = $unwrapDraft(m);
        const i = Number(pos);
        if (i < 0 || i >= map.e.length) {
            rt.raise("map key index out of bounds");
            return $UNIT;
        }
        return map.e[i][0];
    },
    iterAt(rt, col, pos) {
        const c = $unwrapDraft(col);
        if ($isRilObj(c) && c.k === K_MAP) {
            const i = Number(pos);
            if (i < 0 || i >= c.e.length) {
                rt.raise("map iter index out of bounds");
                return $UNIT;
            }
            const [k, v] = c.e[i];
            return $mkTup([k, $draftChild(rt, col, k, v)]);
        }
        return $ops.load(rt, col, pos);
    },
    load(rt, target, key) {
        const t = $unwrapDraft(target);
        if (!$isRilObj(t)) {
            rt.raise("cannot load from non-object");
            return $UNIT;
        }
        switch (t.k) {
            case K_ARR:
                return $ops.arrayGet(rt, target, key);
            case K_TUP:
            case K_SUM:
                return $draftChild(rt, target, Number(key), t.f[Number(key)]);
            case K_REC: {
                if (typeof key === "bigint" || typeof key === "number") {
                    return $ops.recordGet(rt, target, key);
                }
                const kname = $unwrapDraft(key).s;
                const shape = rt.recordShapes[t.shape] ?? [];
                const idx = shape.findIndex(([n]) => n === kname);
                if (idx < 0) {
                    rt.raise(`missing record field '${kname}'`);
                    return $UNIT;
                }
                return $draftChild(rt, target, idx, t.f[idx]);
            }
            case K_MAP: {
                for (const entry of t.e) {
                    if ($eq(rt, entry[0], key))
                        return $draftChild(rt, target, entry[0], entry[1]);
                }
                rt.raise("map key not found");
                return $UNIT;
            }
            case K_STR: {
                const cps = $codePoints(t);
                const i = Number(key);
                if (i < 0 || i >= cps.length) {
                    rt.raise("string index out of bounds");
                    return $UNIT;
                }
                return $mkStr(String.fromCodePoint(cps[i]));
            }
            case K_BYTES: {
                const i = Number(key);
                if (i < 0 || i >= t.b.length) {
                    rt.raise("bytes index out of bounds");
                    return $UNIT;
                }
                return BigInt(t.b[i]);
            }
            default:
                rt.raise("unsupported load target");
                return $UNIT;
        }
    },
    store(rt, target, key, val) {
        const t = $unwrapDraft(target);
        if (!$isRilObj(t)) {
            rt.raise("unsupported store target");
            return $UNIT;
        }
        const ins = $draftInsert(rt, target, val);
        switch (t.k) {
            case K_ARR:
                return $ops.arraySet(rt, target, key, ins);
            case K_TUP:
            case K_SUM:
                t.f[Number(key)] = ins;
                return $UNIT;
            case K_REC: {
                if (typeof key === "bigint" || typeof key === "number") {
                    t.f[Number(key)] = ins;
                    return $UNIT;
                }
                const kname = $unwrapDraft(key).s;
                const shape = rt.recordShapes[t.shape] ?? [];
                const idx = shape.findIndex(([n]) => n === kname);
                if (idx >= 0)
                    t.f[idx] = ins;
                return $UNIT;
            }
            case K_MAP:
                $ops.mapReplace(rt, target, key, ins);
                return $UNIT;
            default:
                rt.raise("unsupported store target");
                return $UNIT;
        }
    },
    safeLoad(rt, target, key) {
        const t = $unwrapDraft(target);
        if (!$isRilObj(t))
            return $NONE;
        switch (t.k) {
            case K_ARR: {
                const i = Number(key);
                return i >= 0 && i < t.e.length ? $some($draftChild(rt, target, i, t.e[i])) : $NONE;
            }
            case K_MAP: {
                for (const entry of t.e) {
                    if ($eq(rt, entry[0], key))
                        return $some($draftChild(rt, target, entry[0], entry[1]));
                }
                return $NONE;
            }
            case K_STR: {
                const cps = $codePoints(t);
                const i = Number(key);
                return i >= 0 && i < cps.length ? $some($mkStr(String.fromCodePoint(cps[i]))) : $NONE;
            }
            case K_BYTES: {
                const i = Number(key);
                return i >= 0 && i < t.b.length ? $some(BigInt(t.b[i])) : $NONE;
            }
            default:
                return $NONE;
        }
    },
    safeMember(rt, opt, key) {
        const o = $unwrapDraft(opt);
        if (!$isRilObj(o) || o.k !== K_SUM || o.tag === 0 || o.f.length === 0)
            return $NONE;
        return $some($ops.load(rt, o.f[0], key));
    },
    slice(rt, target, start, end, inclusive, safe) {
        const t = $unwrapDraft(target);
        if (!$isRilObj(t) || (t.k !== K_STR && t.k !== K_BYTES && t.k !== K_ARR)) {
            if (safe)
                return $NONE;
            rt.raise("unsupported slice target");
            return $UNIT;
        }
        const len = t.k === K_STR ? $codePoints(t).length : t.k === K_BYTES ? t.b.length : t.e.length;
        const s = start === $UNIT ? 0 : Number(start);
        let e = end === $UNIT ? len : Number(end);
        if (inclusive && end !== $UNIT)
            e += 1;
        if (s < 0 || e < s || e > len) {
            if (safe)
                return $NONE;
            rt.raise(`slice ${s}..${e} out of bounds for length ${len}`);
            return $UNIT;
        }
        let out;
        if (t.k === K_STR) {
            out = $mkStr(String.fromCodePoint(...$codePoints(t).slice(s, e)));
        }
        else if (t.k === K_BYTES) {
            out = $mkBytes(t.b.slice(s, e));
        }
        else {
            out = $mkArr(t.e.slice(s, e));
        }
        return safe ? $some(out) : out;
    },
    isTagId(_rt, val, tagId) {
        const v = $unwrapDraft(val);
        return $isRilObj(v) && v.k === K_SUM && v.tag === Number(tagId);
    },
    // @ril-end-section
    handlerPushFn(rt, opId, clo) {
        const arms = new Map();
        arms.set(Number(opId), { kind: ARM_FN, closure: clo });
        rt.handlerStack.push({ promptId: 0, arms });
        return $UNIT;
    },
    handlerPushFnFrame(rt, entries) {
        rt.handlerStack.push({ promptId: 0, arms: decodeArmEntries(entries) });
        return $UNIT;
    },
    handlerPop(rt) {
        rt.handlerStack.pop();
        return $UNIT;
    },
    handlerEnterFn(rt, opId) {
        const found = findHandler(rt, opId);
        if (!found) {
            rt.raise(`unhandled fn effect op ${String(opId)}`);
            return $UNIT;
        }
        const detached = rt.handlerStack.splice(found.idx);
        rt.detachedHandlers.push(detached);
        return found.arm.closure;
    },
    handlerLeaveFn(rt) {
        const saved = rt.detachedHandlers.pop();
        if (saved)
            rt.handlerStack.push(...saved);
        return $UNIT;
    },
    // @ril-section: MATH_FMT
    trunc(rt, x) {
        if (!Number.isFinite(x)) {
            rt.raise("cannot convert non-finite f64 to int");
            return 0n;
        }
        return BigInt(Math.trunc(x));
    },
    // @ril-end-section
    closure(_rt, fn, arity, env) {
        const clo = $mkClo(fn, env);
        clo.arity = Number(arity);
        return clo;
    },
    closureAddress(rt, clo, expectedArity) {
        const c = $unwrapDraft(clo);
        if (!$isRilObj(c) ||
            c.k !== K_CLO ||
            (c.arity !== undefined && c.arity !== Number(expectedArity))) {
            rt.raise("invalid callable");
            return null;
        }
        return c.fn;
    },
    closureEnvironment(rt, clo) {
        const c = $unwrapDraft(clo);
        if (!$isRilObj(c) || c.k !== K_CLO) {
            rt.raise("invalid callable");
            return $UNIT;
        }
        return c.env;
    },
    // @ril-section: COLLECTIONS
    tupleNew(_rt, len) {
        return $mkTup(new Array(Number(len)).fill($UNIT));
    },
    recordNew(_rt, shape, len) {
        return $mkRec(Number(shape), new Array(Number(len)).fill($UNIT));
    },
    tagNNew(_rt, tagId, len) {
        return $mkSum(Number(tagId), new Array(Number(len)).fill($UNIT));
    },
    // @ril-end-section
    // @ril-section: FFI
    ffiSameHandle(_rt, a, b) {
        const va = $unwrapDraft(a);
        const vb = $unwrapDraft(b);
        return ($isRilObj(va) && $isRilObj(vb) && va.k === K_HANDLE && vb.k === K_HANDLE && va.ref === vb.ref);
    },
    // @ril-end-section
    // @ril-section: COLLECTIONS
    arraySplitView(_rt, arr, offset, len) {
        const a = $unwrapDraft(arr);
        if (!$isRilObj(a) || a.k !== K_ARR)
            return arr;
        const o = Math.max(0, Number(offset));
        const l = Math.max(0, Number(len));
        return $mkArr(a.e.slice(o, o + l));
    },
    arraySplitCommit(_rt, arr, view, offset) {
        const a = $unwrapDraft(arr);
        const v = $unwrapDraft(view);
        if (!$isRilObj(a) || a.k !== K_ARR || !$isRilObj(v) || v.k !== K_ARR)
            return $UNIT;
        const o = Math.max(0, Number(offset));
        for (let i = 0; i < v.e.length && o + i < a.e.length; i++) {
            a.e[o + i] = v.e[i];
        }
        return $UNIT;
    },
    // @ril-end-section
    // @ril-section: ATOMICS
    atomicInitStack(rt, _slot, rawInit, bits = 64) {
        const id = rt.nextSyncId++;
        rt.atomics.set(id, BigInt.asUintN(bits, BigInt(rawInit)));
        return BigInt(id);
    },
    atomicAlloc(rt, rawInit, bits = 64) {
        const id = rt.nextSyncId++;
        rt.atomics.set(id, BigInt.asUintN(bits, BigInt(rawInit)));
        return BigInt(id);
    },
    atomicFree(rt, handle) {
        rt.atomics.delete(Number(handle));
        return $UNIT;
    },
    atomicLoad(rt, handle, _ord, bits = 64) {
        return BigInt.asUintN(bits, rt.atomics.get(Number(handle)) ?? 0n);
    },
    atomicStore(rt, handle, val, _ord, bits = 64) {
        rt.atomics.set(Number(handle), BigInt.asUintN(bits, BigInt(val)));
        return $UNIT;
    },
    atomicSwap(rt, handle, val, _ord, bits = 64) {
        const id = Number(handle);
        const prev = BigInt.asUintN(bits, rt.atomics.get(id) ?? 0n);
        rt.atomics.set(id, BigInt.asUintN(bits, BigInt(val)));
        return prev;
    },
    atomicFetchAdd(rt, handle, delta, _ord, bits = 64) {
        const id = Number(handle);
        const prev = BigInt.asUintN(bits, rt.atomics.get(id) ?? 0n);
        rt.atomics.set(id, BigInt.asUintN(bits, prev + BigInt(delta)));
        return prev;
    },
    atomicFetchSub(rt, handle, delta, _ord, bits = 64) {
        const id = Number(handle);
        const prev = BigInt.asUintN(bits, rt.atomics.get(id) ?? 0n);
        rt.atomics.set(id, BigInt.asUintN(bits, prev - BigInt(delta)));
        return prev;
    },
    atomicCas(rt, handle, expected, desired, _ord, outPrev, bits = 64) {
        const id = Number(handle);
        const cur = BigInt.asUintN(bits, rt.atomics.get(id) ?? 0n);
        outPrev[0] = cur;
        if (cur === BigInt.asUintN(bits, BigInt(expected))) {
            rt.atomics.set(id, BigInt.asUintN(bits, BigInt(desired)));
            return true;
        }
        return false;
    },
    // @ril-end-section
    // @ril-section: PAR_SYNC
    mutexNew(rt, initVal, _payloadBytes) {
        const id = rt.nextSyncId++;
        rt.mutexes.set(id, { val: initVal, locked: false });
        return BigInt(id);
    },
    mutexLock(rt, handle) {
        const entry = rt.mutexes.get(Number(handle));
        if (!entry)
            return $UNIT;
        if (entry.locked) {
            rt.raise("re-entrant Mutex::lock deadlock");
            return $UNIT;
        }
        entry.locked = true;
        return entry.val;
    },
    mutexTryLock(rt, handle, outVal) {
        const entry = rt.mutexes.get(Number(handle));
        if (!entry || entry.locked)
            return false;
        entry.locked = true;
        outVal[0] = entry.val;
        return true;
    },
    mutexUnlock(rt, handle) {
        const entry = rt.mutexes.get(Number(handle));
        if (entry)
            entry.locked = false;
        return $UNIT;
    },
    mutexSet(rt, handle, val) {
        const entry = rt.mutexes.get(Number(handle));
        if (!entry)
            return $UNIT;
        if (entry.locked) {
            rt.raise("re-entrant Mutex::set deadlock");
            return $UNIT;
        }
        entry.val = val;
        return $UNIT;
    },
    mutexFree(rt, handle) {
        rt.mutexes.delete(Number(handle));
        return $UNIT;
    },
    chanNew(rt, cap, _elemBytes) {
        const c = Number(cap);
        if (c <= 0)
            return 0n;
        const id = rt.nextSyncId++;
        rt.channels.set(id, { cap: c, buf: [], txClosed: false, rxClosed: false });
        return BigInt(id);
    },
    chanSend(rt, handle, val, modeFlags) {
        const ch = rt.channels.get(Number(handle));
        if (!ch || ch.rxClosed || ch.txClosed)
            return 2n;
        const flags = Number(modeFlags);
        const isTry = (flags & 1) !== 0;
        const isNew = (flags & 2) !== 0;
        if (ch.buf.length < ch.cap) {
            ch.buf.push([val, isNew]);
            return 0n;
        }
        if (isTry)
            return 1n;
        rt.raise("Channel::send blocked on full channel in single-threaded JS runtime");
        return 2n;
    },
    chanRecv(rt, handle, outBuf, modeFlags) {
        const ch = rt.channels.get(Number(handle));
        if (!ch)
            return 2n;
        const flags = Number(modeFlags);
        const isTry = (flags & 1) !== 0;
        const isRecvNew = (flags & 2) !== 0;
        if (ch.buf.length > 0) {
            const [rawVal, wasNew] = ch.buf.shift();
            outBuf[0] = isRecvNew && !wasNew ? $clone(rt, rawVal) : rawVal;
            return 0n;
        }
        if (ch.txClosed)
            return 2n;
        if (isTry)
            return 1n;
        rt.raise("Channel::recv blocked on empty channel in single-threaded JS runtime");
        return 2n;
    },
    chanCloseTx(rt, handle) {
        const ch = rt.channels.get(Number(handle));
        if (ch) {
            ch.txClosed = true;
            if (ch.rxClosed)
                rt.channels.delete(Number(handle));
        }
        return $UNIT;
    },
    chanCloseRx(rt, handle) {
        const ch = rt.channels.get(Number(handle));
        if (ch) {
            ch.rxClosed = true;
            ch.buf.length = 0;
            if (ch.txClosed)
                rt.channels.delete(Number(handle));
        }
        return $UNIT;
    },
    sharedCellNew(rt, init) {
        const id = rt.nextSyncId++;
        rt.sharedCells.set(id, init);
        return BigInt(id);
    },
    sharedCellLoad(rt, handle) {
        return rt.sharedCells.get(Number(handle)) ?? $UNIT;
    },
    sharedCellStore(rt, handle, val) {
        rt.sharedCells.set(Number(handle), val);
        return $UNIT;
    },
    sharedCellCas(rt, handle, expected, next) {
        const id = Number(handle);
        const cur = rt.sharedCells.get(id);
        if (cur === expected) {
            rt.sharedCells.set(id, next);
            return true;
        }
        return false;
    },
    // @ril-end-section
    // @ril-section: CONC
    concSimEnter(rt, seed, startMs) {
        const prev = rt.conc.mode;
        const idx = rt.conc.savedModes.length;
        rt.conc.savedModes.push(prev);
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
        rt.conc.mode = { kind: "sim", simCtx };
        simMarkRunnable(rt.activeFiber, simCtx);
        return BigInt(idx);
    },
    concSimExit(rt, _prev) {
        const exitingCtx = rt.conc.mode.simCtx;
        const saved = rt.conc.savedModes.pop();
        if (saved)
            rt.conc.mode = saved;
        if (exitingCtx && rt.activeFiber.simCtx === exitingCtx) {
            simMarkParkedOrDone(rt.activeFiber);
            rt.activeFiber.simCtx = rt.conc.mode.simCtx;
            if (rt.conc.mode.simCtx) {
                simMarkRunnable(rt.activeFiber, rt.conc.mode.simCtx);
            }
        }
        return $UNIT;
    },
    concHostEnter(rt) {
        const prev = rt.conc.mode;
        const idx = rt.conc.savedModes.length;
        rt.conc.savedModes.push(prev);
        rt.conc.mode = { kind: "host", simCtx: null };
        return BigInt(idx);
    },
    concHostExit(rt, _prev) {
        const saved = rt.conc.savedModes.pop();
        if (saved)
            rt.conc.mode = saved;
        return $UNIT;
    },
    concClockMs(rt) {
        if (rt.conc.mode.simCtx)
            return rt.conc.mode.simCtx.nowMs;
        return rt.host.timeNowMs ? rt.host.timeNowMs(rt) : 0n;
    },
    concClockNs(rt) {
        if (rt.conc.mode.simCtx)
            return rt.conc.mode.simCtx.nowMs * 1000000n;
        return rt.host.timeNowNs ? rt.host.timeNowNs(rt) : 0n;
    },
    concSleepMs(rt, ms) {
        const dur = BigInt(ms);
        const simCtx = rt.conc.mode.simCtx;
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
        const simCtx = rt.conc.mode.simCtx;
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
        const id = rt.conc.nextId++;
        rt.conc.scopes.set(id, []);
        return BigInt(id);
    },
    concScopeExit(rt, scopeId) {
        const sid = Number(scopeId);
        const list = rt.conc.scopes.get(sid);
        rt.conc.scopes.delete(sid);
        if (list) {
            for (let i = list.length - 1; i >= 0; i--) {
                const tid = list[i];
                const task = rt.conc.tasks.get(tid);
                if (task) {
                    if (!task.done)
                        cancelFiber(rt, task.fiber);
                    rt.conc.tasks.delete(tid);
                }
            }
        }
        return $UNIT;
    },
    concSpawn(rt, scopeId, taskClo) {
        const clo = $unwrapDraft(taskClo);
        const tid = rt.conc.nextId++;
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
            const simCtx = childFiber.simCtx;
            for (const waiter of task.waiters) {
                if (simCtx)
                    simCtx.waiters.delete(waiter.fiber);
                simMarkRunnable(waiter.fiber, simCtx);
            }
            task.waiters.length = 0;
        });
        task.promise = p;
        rt.conc.tasks.set(tid, task);
        const list = rt.conc.scopes.get(Number(scopeId));
        if (list)
            list.push(tid);
        return BigInt(tid);
    },
    concJoin(rt, taskId) {
        const task = rt.conc.tasks.get(Number(taskId));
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
        const simCtx = parentFiber.simCtx;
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
        const simCtx = parentFiber.simCtx;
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
        const simCtx = parentFiber.simCtx;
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
        const simCtx = rt.conc.mode.simCtx;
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
        const id = rt.conc.nextId++;
        rt.conc.chans.set(id, {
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
        const ch = rt.conc.chans.get(Number(handle));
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
        const ch = rt.conc.chans.get(Number(handle));
        if (!ch || ch.rxClosed || ch.txClosed)
            return 2n;
        const isNew = (Number(modeFlags) & 1) !== 0;
        if (ch.buf.length < ch.cap) {
            ch.buf.push([val, isNew]);
            wakeOneConcWaiter(ch.recvWaiters);
            return 0n;
        }
        const fiber = rt.activeFiber;
        const simCtx = fiber.simCtx;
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
        const ch = rt.conc.chans.get(Number(handle));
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
        const ch = rt.conc.chans.get(Number(handle));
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
        const simCtx = fiber.simCtx;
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
        const ch = rt.conc.chans.get(id);
        if (ch) {
            ch.txClosed = true;
            wakeAllConcWaiters(ch.recvWaiters);
            if (ch.rxClosed && ch.buf.length === 0)
                rt.conc.chans.delete(id);
        }
        return $UNIT;
    },
    concChanCloseRx(rt, handle) {
        const id = Number(handle);
        const ch = rt.conc.chans.get(id);
        if (ch) {
            ch.rxClosed = true;
            ch.buf.length = 0;
            wakeAllConcWaiters(ch.sendWaiters);
            if (ch.txClosed)
                rt.conc.chans.delete(id);
        }
        return $UNIT;
    },
    concWatchNew(rt, init) {
        const id = rt.conc.nextId++;
        rt.conc.watches.set(id, { val: init, version: 0n, closed: false, waiters: [] });
        return BigInt(id);
    },
    concWatchSend(rt, handle, val) {
        const w = rt.conc.watches.get(Number(handle));
        if (w && !w.closed) {
            w.val = val;
            w.version += 1n;
            wakeAllConcWaiters(w.waiters);
        }
        return $UNIT;
    },
    concWatchLatest(rt, handle, outSlot) {
        const w = rt.conc.watches.get(Number(handle));
        if (!w) {
            outSlot[0] = $UNIT;
            return 0n;
        }
        outSlot[0] = w.val;
        return w.version;
    },
    concWatchChanged(rt, handle, since, outSlot) {
        const w = rt.conc.watches.get(Number(handle));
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
        const simCtx = fiber.simCtx;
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
        const w = rt.conc.watches.get(Number(handle));
        if (w) {
            w.closed = true;
            wakeAllConcWaiters(w.waiters);
        }
        return $UNIT;
    },
    // @ril-end-section
    // @ril-section: SYS_BUF
    sysBufAlloc(rt, count, init, elemSize, elemKind) {
        const len = Number(count);
        const es = Number(elemSize);
        const ek = Number(elemKind);
        if (!Number.isSafeInteger(len) || len < 0 || es <= 0 || ek < 0 || ek > 6)
            return 0n;
        const typed = mkSysBufTypedArray(es, ek, len);
        let entry;
        if (typed !== null) {
            fillSysBufTyped(typed, init, 0, len);
            entry = { elemSize: es, elemKind: ek, len, typed, values: null, recordWords: 0 };
        }
        else if (ek === 3) {
            const rw = Math.floor(es / 8);
            if (rw <= 0)
                return 0n;
            const rec = $unwrapDraft(init);
            const vals = new Array(len * rw);
            for (let i = 0; i < len; i++) {
                for (let w = 0; w < rw; w++) {
                    vals[i * rw + w] = rec.f[w];
                }
            }
            entry = { elemSize: es, elemKind: ek, len, typed: null, values: vals, recordWords: rw };
        }
        else {
            const vals = new Array(len).fill(init);
            entry = { elemSize: es, elemKind: ek, len, typed: null, values: vals, recordWords: 0 };
        }
        const id = rt.nextSyncId++;
        rt.sysBufs.set(id, entry);
        return BigInt(id);
    },
    sysBufAllocF64(rt, count, init) {
        return $ops.sysBufAlloc(rt, count, init, 8n, 2n);
    },
    sysBufFree(rt, handle) {
        rt.sysBufs.delete(Number(handle));
        return $UNIT;
    },
    sysBufLen(rt, handle) {
        const e = rt.sysBufs.get(Number(handle));
        return BigInt(e ? e.len : 0);
    },
    sysBufGet(rt, handle, idx) {
        const e = rt.sysBufs.get(Number(handle));
        const i = Number(idx);
        if (!e || i < 0 || i >= e.len)
            return $UNIT;
        if (e.typed !== null) {
            if (e.typed instanceof Float32Array || e.typed instanceof Float64Array) {
                return e.typed[i];
            }
            if (e.typed instanceof BigUint64Array || e.typed instanceof BigInt64Array) {
                return e.typed[i];
            }
            return BigInt(e.typed[i]);
        }
        return e.values[i];
    },
    sysBufSet(rt, handle, idx, val) {
        const e = rt.sysBufs.get(Number(handle));
        const i = Number(idx);
        if (!e || i < 0 || i >= e.len)
            return $UNIT;
        if (e.typed !== null) {
            if (e.typed instanceof BigUint64Array) {
                e.typed[i] = BigInt.asUintN(64, BigInt(val));
            }
            else if (e.typed instanceof BigInt64Array) {
                e.typed[i] = BigInt.asIntN(64, BigInt(val));
            }
            else {
                e.typed[i] = Number(val);
            }
        }
        else if (e.elemKind === 3 && e.values !== null) {
            const rec = $unwrapDraft(val);
            const base = i * e.recordWords;
            for (let w = 0; w < e.recordWords; w++)
                e.values[base + w] = rec.f[w];
        }
        else if (e.values !== null) {
            e.values[i] = val;
        }
        return $UNIT;
    },
    sysBufGetF64(rt, handle, idx) {
        const e = rt.sysBufs.get(Number(handle));
        const i = Number(idx);
        if (!e || i < 0 || i >= e.len || !(e.typed instanceof Float64Array))
            return 0.0;
        return e.typed[i];
    },
    sysBufSetF64(rt, handle, idx, val) {
        const e = rt.sysBufs.get(Number(handle));
        const i = Number(idx);
        if (e && i >= 0 && i < e.len && e.typed instanceof Float64Array) {
            e.typed[i] = Number(val);
        }
        return $UNIT;
    },
    sysBufGetWord(rt, handle, idx, wordIdx) {
        const e = rt.sysBufs.get(Number(handle));
        const i = Number(idx);
        const w = Number(wordIdx);
        if (!e?.values || i < 0 || i >= e.len || w < 0 || w >= e.recordWords)
            return $UNIT;
        return e.values[i * e.recordWords + w];
    },
    sysBufGetWordF64(rt, handle, idx, wordIdx) {
        const e = rt.sysBufs.get(Number(handle));
        const i = Number(idx);
        const w = Number(wordIdx);
        if (!e?.values || i < 0 || i >= e.len || w < 0 || w >= e.recordWords)
            return 0.0;
        return Number(e.values[i * e.recordWords + w]);
    },
    sysBufSetWord(rt, handle, idx, wordIdx, val) {
        const e = rt.sysBufs.get(Number(handle));
        const i = Number(idx);
        const w = Number(wordIdx);
        if (e?.values && i >= 0 && i < e.len && w >= 0 && w < e.recordWords) {
            e.values[i * e.recordWords + w] = val;
        }
        return $UNIT;
    },
    sysBufFill(rt, handle, val) {
        const e = rt.sysBufs.get(Number(handle));
        if (!e || e.len === 0)
            return $UNIT;
        if (e.typed !== null) {
            fillSysBufTyped(e.typed, val, 0, e.len);
        }
        else if (e.elemKind === 3 && e.values !== null) {
            const rec = $unwrapDraft(val);
            for (let i = 0; i < e.len; i++) {
                for (let w = 0; w < e.recordWords; w++)
                    e.values[i * e.recordWords + w] = rec.f[w];
            }
        }
        else if (e.values !== null) {
            e.values.fill(val);
        }
        return $UNIT;
    },
    sysBufFillF64(rt, handle, val) {
        const e = rt.sysBufs.get(Number(handle));
        if (e && e.typed instanceof Float64Array)
            e.typed.fill(Number(val));
        return $UNIT;
    },
    sysBufCopyFrom(rt, dstH, dstOff, srcH, srcOff, count) {
        const dst = rt.sysBufs.get(Number(dstH));
        const src = rt.sysBufs.get(Number(srcH));
        const d = Number(dstOff);
        const s = Number(srcOff);
        const n = Number(count);
        if (!dst ||
            !src ||
            dst.elemSize !== src.elemSize ||
            dst.elemKind !== src.elemKind ||
            d < 0 ||
            s < 0 ||
            n < 0 ||
            d + n > dst.len ||
            s + n > src.len) {
            return false;
        }
        if (n === 0)
            return true;
        if (dst.typed !== null && src.typed !== null) {
            if (dst === src) {
                dst.typed.copyWithin(d, s, s + n);
            }
            else {
                dst.typed.set(src.typed.subarray(s, s + n), d);
            }
            return true;
        }
        if (dst.values !== null && src.values !== null) {
            const stride = dst.recordWords > 0 ? dst.recordWords : 1;
            const slice = src.values.slice(s * stride, (s + n) * stride);
            for (let i = 0; i < slice.length; i++) {
                dst.values[d * stride + i] = slice[i];
            }
            return true;
        }
        return false;
    },
    sysBufCopyWithin(rt, handle, srcOff, dstOff, count) {
        return $ops.sysBufCopyFrom(rt, handle, dstOff, handle, srcOff, count);
    },
    sysBufEqual(rt, aH, bH) {
        const a = rt.sysBufs.get(Number(aH));
        const b = rt.sysBufs.get(Number(bH));
        if (!a || !b || a.len !== b.len || a.elemSize !== b.elemSize || a.elemKind !== b.elemKind) {
            return false;
        }
        if (a.typed !== null && b.typed !== null) {
            for (let i = 0; i < a.len; i++) {
                if (a.typed[i] !== b.typed[i])
                    return false;
            }
            return true;
        }
        if (a.values !== null && b.values !== null) {
            for (let i = 0; i < a.values.length; i++) {
                if (!$eq(rt, a.values[i], b.values[i]))
                    return false;
            }
            return true;
        }
        return false;
    },
    sysBufResize(rt, handle, newLenV, fill) {
        const e = rt.sysBufs.get(Number(handle));
        const newLen = Number(newLenV);
        if (!e || !Number.isSafeInteger(newLen) || newLen < 0)
            return false;
        if (newLen === e.len)
            return true;
        const keep = Math.min(e.len, newLen);
        if (e.typed !== null) {
            const next = mkSysBufTypedArray(e.elemSize, e.elemKind, newLen);
            if (!next)
                return false;
            if (keep > 0) {
                next.set(e.typed.subarray(0, keep), 0);
            }
            if (newLen > e.len) {
                fillSysBufTyped(next, fill, e.len, newLen);
            }
            e.typed = next;
            e.len = newLen;
            return true;
        }
        if (e.values !== null) {
            if (e.elemKind === 3) {
                const rw = e.recordWords;
                const next = new Array(newLen * rw);
                for (let i = 0; i < keep * rw; i++)
                    next[i] = e.values[i];
                if (newLen > e.len) {
                    const rec = $unwrapDraft(fill);
                    for (let i = e.len; i < newLen; i++) {
                        for (let w = 0; w < rw; w++)
                            next[i * rw + w] = rec.f[w];
                    }
                }
                e.values = next;
            }
            else {
                const next = new Array(newLen);
                for (let i = 0; i < keep; i++)
                    next[i] = e.values[i];
                for (let i = e.len; i < newLen; i++)
                    next[i] = fill;
                e.values = next;
            }
            e.len = newLen;
            return true;
        }
        return false;
    },
    sysBufResizeF64(rt, handle, newLenV, fill) {
        return $ops.sysBufResize(rt, handle, newLenV, fill);
    },
    // @ril-end-section
    // @ril-section: OS_HOST
    sysRandomFill(rt, dst) {
        const cryptoObj = globalThis.crypto;
        if (!cryptoObj || typeof cryptoObj.getRandomValues !== "function") {
            return -9n;
        }
        if (typeof dst === "bigint" && rt.sysBufs) {
            const entry = rt.sysBufs.get(Number(dst));
            if (!entry || !(entry.typed instanceof Uint8Array))
                return -8n;
            const view = entry.typed;
            let off = 0;
            while (off < view.length) {
                const chunkLen = Math.min(65536, view.length - off);
                cryptoObj.getRandomValues(view.subarray(off, off + chunkLen));
                off += chunkLen;
            }
            return 0n;
        }
        const target = $unwrapDraft(dst);
        if (!$isRilObj(target) || target.k !== K_ARR) {
            return -8n;
        }
        const n = target.e.length;
        let off = 0;
        while (off < n) {
            const chunkLen = Math.min(65536, n - off);
            const chunk = new Uint8Array(chunkLen);
            cryptoObj.getRandomValues(chunk);
            for (let i = 0; i < chunkLen; i++) {
                target.e[off + i] = BigInt(chunk[i]);
            }
            off += chunkLen;
        }
        return 0n;
    },
    // @ril-end-section
    finish(rt, value) {
        if (rt.unwindState === UNWIND_PANIC) {
            const trace = rt.panicTrace ?? rt.formatStackTrace();
            const msg = trace
                ? `[RT_PANIC] ${rt.panicMessage}\n${trace}`
                : `[RT_PANIC] ${rt.panicMessage}`;
            if (rt.host.eprintRaw)
                rt.host.eprintRaw(`${msg}\n`);
            else
                CONSOLE_GLOBAL.console?.error(msg);
            return 1;
        }
        if (rt.unwindState === UNWIND_EXIT) {
            return rt.exitCode;
        }
        const v = $unwrapDraft(value);
        if ($isRilObj(v) && v.k === K_SUM && v.tag === TAG_ERR && v.f.length === 1) {
            const msg = $unwrapDraft(v.f[0]);
            const text = $isRilObj(msg) && msg.k === K_STR ? msg.s : String(msg);
            if (rt.host.eprintRaw)
                rt.host.eprintRaw(`${text}\n`);
            else
                CONSOLE_GLOBAL.console?.error(text);
            return 1;
        }
        return 0;
    },
};
