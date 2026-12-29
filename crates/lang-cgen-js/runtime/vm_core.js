// @ril/runtime/vm_core — Generator-Stack Trampoline VM core, fiber lifecycle, and op registry.
import { $clone, $cmp, $decodeUtf8, $draftAbort, $draftBegin, $draftCommit, $draftRead, $encodeUtf8, $eq, $err, $inspectStr, $inspectTyped, $intDiv, $intRem, $intShl, $intShr, $isRilObj, $mathFma, $mathFmaF32, $mathRound, $mkArr, $mkBytes, $mkClo, $mkCtl, $mkMap, $mkRec, $mkStr, $mkSum, $mkTup, $NONE, $ok, $parseF64, $some, $text, $UNIT, $UNWIND_PROPAGATE, $unitTag, $unwrapDraft, K_ARR, K_CLO, K_CTL, K_STR, K_SUM, TAG_ERR, } from "./values.js";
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
let concHooks = null;
let arenaChargeHook = null;
export function registerConcHooks(hooks) {
    concHooks = hooks;
}
export function getConcHooks() {
    return concHooks;
}
export function registerArenaChargeHook(hook) {
    arenaChargeHook = hook;
}
export function chargeArenaArrayPush(rt, arr) {
    return arenaChargeHook ? arenaChargeHook(rt, arr) : true;
}
export function cloneFiberHandlers(rt, child) {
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
}
export function cancelFiber(rt, fiber) {
    if (fiber.cancelled)
        return;
    fiber.cancelled = true;
    if (concHooks)
        concHooks.onFiberCancel(fiber);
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
    if (concHooks)
        concHooks.onFiberParkedOrDone(fiber);
}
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
            if (concHooks)
                concHooks.onFiberParkedOrDone(fiber);
            resolve(v);
        };
        const finishErr = (e) => {
            if (settled)
                return;
            settled = true;
            fiber.onCancelResolve = null;
            if (onSettled)
                onSettled($UNIT);
            if (concHooks)
                concHooks.onFiberParkedOrDone(fiber);
            reject(e);
        };
        fiber.onCancelResolve = () => finishOk($UNIT);
        function pump(nextInput) {
            if (fiber.cancelled) {
                finishOk($UNIT);
                return;
            }
            if (concHooks)
                concHooks.onFiberRunnable(fiber);
            try {
                const res = drive(rt, (promise, onResolve, onReject, cancel) => {
                    fiber.activeCancel = cancel ?? null;
                    if (concHooks)
                        concHooks.onFiberParkedOrDone(fiber);
                    Promise.resolve(promise).then((raw) => {
                        fiber.activeCancel = null;
                        if (fiber.cancelled) {
                            finishOk($UNIT);
                            return;
                        }
                        if (concHooks)
                            concHooks.onFiberRunnable(fiber);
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
                        if (concHooks)
                            concHooks.onFiberRunnable(fiber);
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
    // @ril-section: COLLECTIONS | PAR_SYNC | CONC
    $clone,
    // @ril-end-section
    $eq,
    $cmp,
    $text,
    $inspectStr,
    $inspectTyped,
    // @ril-section: MATH_FMT
    $mathRound,
    $mathFma,
    $mathFmaF32,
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
    isTagId(_rt, val, tagId) {
        const v = $unwrapDraft(val);
        return $isRilObj(v) && v.k === K_SUM && v.tag === Number(tagId);
    },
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
export function registerOps(partial) {
    Object.assign($ops, partial);
}
