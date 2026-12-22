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
export class RilAbortError extends Error {
    constructor(message) {
        super(message);
        this.name = "RilAbortError";
    }
}
export function createRuntime(options = {}) {
    const rt = {
        tagNames: options.tagNames ?? [],
        recordShapes: options.recordShapes ?? [],
        rodata: options.rodata ?? [],
        host: options.host ?? {},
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
        pendingUnwind: null,
        nextPromptId: 1,
        sharedProxies: new WeakMap(),
        raise(message) {
            if (this.unwindState === UNWIND_PANIC ||
                this.suspendedUnwinds.some((s) => s.state === UNWIND_PANIC)) {
                throw new RilAbortError(`double panic during unwind: ${message}`);
            }
            this.unwindState = UNWIND_PANIC;
            this.panicMessage = String(message);
            this.panicTrace = this.formatStackTrace();
        },
        setExit(code) {
            this.unwindState = UNWIND_EXIT;
            this.exitCode = Number(code);
        },
        enterCleanup() {
            this.suspendedUnwinds.push({
                state: this.unwindState,
                panicMessage: this.panicMessage,
                panicTrace: this.panicTrace,
                exitCode: this.exitCode,
                ctlAbortTarget: this.ctlAbortTarget,
            });
            this.unwindState = UNWIND_NONE;
            this.panicMessage = null;
            this.panicTrace = null;
            this.ctlAbortTarget = null;
        },
        leaveCleanup() {
            const prev = this.suspendedUnwinds.pop();
            if (prev && this.unwindState === UNWIND_NONE) {
                this.unwindState = prev.state;
                this.panicMessage = prev.panicMessage;
                this.panicTrace = prev.panicTrace;
                this.exitCode = prev.exitCode;
                this.ctlAbortTarget = prev.ctlAbortTarget;
            }
        },
        formatStackTrace() {
            const lines = [];
            for (let i = this.callStack.length - 1; i >= 0; i--) {
                const f = this.callStack[i];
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
function isAwaitSignal(v) {
    return v !== null && typeof v === "object" && "$rilAwait" in v && v.$rilAwait;
}
// --- Core synchronous/async trampoline driver ---
export function drive(rt, onAwait, initialInput = { u: false, v: undefined }, stopDepth = 0) {
    let input = initialInput;
    while (rt.callStack.length > stopDepth) {
        if (rt.callStack.length > MAX_FRAMES) {
            throw new RilAbortError("Ril call stack limit exceeded (@abort)");
        }
        const top = rt.callStack[rt.callStack.length - 1];
        if (top.kind !== FRAME_FN) {
            rt.callStack.pop();
            if (top.kind === FRAME_LEAVE_FN_HANDLER) {
                const saved = rt.detachedHandlers.pop();
                if (saved)
                    rt.handlerStack.push(...saved);
                continue;
            }
            if (top.kind === FRAME_CLEANUP_GUARD) {
                rt.leaveCleanup();
                continue;
            }
            if (top.kind === FRAME_UNWIND_STOP) {
                if (input.u && rt.unwindState === UNWIND_ABORT) {
                    rt.unwindState = UNWIND_NONE;
                    input = { u: false, v: $UNIT };
                }
                continue;
            }
            if (top.kind === FRAME_CTL_PROMPT) {
                while (rt.handlerStack.length > top.handlerBase) {
                    rt.handlerStack.pop();
                }
                if (input.u &&
                    rt.unwindState === UNWIND_CTL_ABORT &&
                    rt.ctlAbortTarget &&
                    rt.ctlAbortTarget.promptId === top.promptId) {
                    const { closure, packedArgs } = rt.ctlAbortTarget;
                    rt.unwindState = UNWIND_NONE;
                    rt.ctlAbortTarget = null;
                    rt.callStack.push({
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
            rt.callStack.pop();
            if (step.value === $UNWIND_PROPAGATE || rt.unwindState !== UNWIND_NONE) {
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
            rt.callStack.push({ kind: FRAME_CLEANUP_GUARD });
        }
        switch (cmd.op) {
            case OP_CALL: {
                const fn = cmd.fn;
                rt.callStack.push({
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
                rt.callStack.push({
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
                const detached = rt.handlerStack.splice(found.idx);
                rt.detachedHandlers.push(detached);
                rt.callStack.push({ kind: FRAME_LEAVE_FN_HANDLER });
                const clo = found.arm.closure;
                rt.callStack.push({
                    kind: FRAME_FN,
                    gen: clo.fn(rt, clo.env, ...cmd.args),
                    name: clo.fn.$rilName ?? "fn_handler",
                    loc: clo.fn.$rilLoc ?? null,
                });
                input = { u: false, v: undefined };
                break;
            }
            case OP_WITH_CTL: {
                const promptId = rt.nextPromptId++;
                const arms = decodeArmEntries(cmd.entries);
                const handlerBase = rt.handlerStack.length;
                rt.handlerStack.push({ promptId, arms });
                rt.callStack.push({ kind: FRAME_CTL_PROMPT, promptId, handlerBase });
                const body = $unwrapDraft(cmd.body);
                rt.callStack.push({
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
                    const detached = rt.handlerStack.splice(idx);
                    rt.detachedHandlers.push(detached);
                    rt.callStack.push({ kind: FRAME_LEAVE_FN_HANDLER });
                    rt.callStack.push({
                        kind: FRAME_FN,
                        gen: clo.fn(rt, clo.env, $UNIT),
                        name: "ctl_tail0",
                        loc: null,
                    });
                    input = { u: false, v: undefined };
                }
                else if (arm.kind === ARM_CTL_TAIL_DIRECT_1) {
                    const detached = rt.handlerStack.splice(idx);
                    rt.detachedHandlers.push(detached);
                    rt.callStack.push({ kind: FRAME_LEAVE_FN_HANDLER });
                    rt.callStack.push({
                        kind: FRAME_FN,
                        gen: clo.fn(rt, clo.env, rawArgs[0], $UNIT),
                        name: "ctl_tail1",
                        loc: null,
                    });
                    input = { u: false, v: undefined };
                }
                else if (arm.kind === ARM_CTL_TAIL_DIRECT_2) {
                    const detached = rt.handlerStack.splice(idx);
                    rt.detachedHandlers.push(detached);
                    rt.callStack.push({ kind: FRAME_LEAVE_FN_HANDLER });
                    rt.callStack.push({
                        kind: FRAME_FN,
                        gen: clo.fn(rt, clo.env, rawArgs[0], rawArgs[1], $UNIT),
                        name: "ctl_tail2",
                        loc: null,
                    });
                    input = { u: false, v: undefined };
                }
                else if (arm.kind === ARM_CTL_TAIL) {
                    const detached = rt.handlerStack.splice(idx);
                    rt.detachedHandlers.push(detached);
                    rt.callStack.push({ kind: FRAME_LEAVE_FN_HANDLER });
                    rt.callStack.push({
                        kind: FRAME_FN,
                        gen: clo.fn(rt, clo.env, packArgs(), $UNIT),
                        name: "ctl_tail",
                        loc: null,
                    });
                    input = { u: false, v: undefined };
                }
                else if (arm.kind === ARM_CTL_ABORT) {
                    rt.unwindState = UNWIND_CTL_ABORT;
                    rt.ctlAbortTarget = { promptId: frame.promptId, closure: clo, packedArgs: packArgs() };
                    input = { u: true, v: undefined };
                }
                else {
                    let promptCallIdx = -1;
                    for (let j = rt.callStack.length - 1; j >= 0; j--) {
                        const cf = rt.callStack[j];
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
                    const capturedCalls = rt.callStack.splice(promptCallIdx);
                    const capturedHandlers = rt.handlerStack.splice(idx);
                    const k = $mkCtl(capturedCalls, capturedHandlers, frame.promptId);
                    rt.callStack.push({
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
                shiftPromptBases(k.callFrames, rt.handlerStack.length);
                rt.handlerStack.push(...k.handlerFrames);
                rt.callStack.push(...k.callFrames);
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
                shiftPromptBases(k.callFrames, rt.handlerStack.length);
                rt.callStack.push({ kind: FRAME_UNWIND_STOP });
                rt.handlerStack.push(...k.handlerFrames);
                rt.callStack.push(...k.callFrames);
                rt.unwindState = UNWIND_ABORT;
                input = { u: true, v: undefined };
                break;
            }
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
                    return onAwait(res.promise, res.onResolve, res.onReject);
                }
                input = { u: rt.unwindState !== UNWIND_NONE, v: res };
                break;
            }
            default:
                rt.raise(`unknown trampoline op ${String(cmd.op)}`);
                input = { u: true, v: undefined };
        }
    }
    return input;
}
export function runSync(rt, fn, env, args) {
    const stopDepth = rt.callStack.length;
    rt.callStack.push({
        kind: FRAME_FN,
        gen: fn(rt, env, ...args),
        name: fn.$rilName ?? fn.name,
        loc: fn.$rilLoc ?? null,
    });
    const res = drive(rt, null, { u: false, v: undefined }, stopDepth);
    return "$suspended" in res ? $UNIT : (res.v ?? $UNIT);
}
export function runAsync(rt, fn, env, args) {
    const stopDepth = rt.callStack.length;
    rt.callStack.push({
        kind: FRAME_FN,
        gen: fn(rt, env, ...args),
        name: fn.$rilName ?? fn.name,
        loc: fn.$rilLoc ?? null,
    });
    return new Promise((resolve, reject) => {
        function pump(nextInput) {
            try {
                const res = drive(rt, (promise, onResolve, onReject) => {
                    Promise.resolve(promise).then((raw) => {
                        try {
                            const v = onResolve ? onResolve(raw) : raw;
                            pump({ u: rt.unwindState !== UNWIND_NONE, v });
                        }
                        catch (e) {
                            reject(e);
                        }
                    }, (err) => {
                        try {
                            let v;
                            if (onReject) {
                                v = onReject(err);
                            }
                            else {
                                rt.raise(String(err));
                                v = $UNIT;
                            }
                            pump({ u: rt.unwindState !== UNWIND_NONE, v });
                        }
                        catch (e) {
                            reject(e);
                        }
                    });
                    return { $suspended: true };
                }, nextInput, stopDepth);
                if ("$suspended" in res)
                    return;
                resolve(res.v ?? $UNIT);
            }
            catch (e) {
                reject(e);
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
    $draftBegin,
    $draftRead,
    $draftCommit,
    $draftAbort,
    $clone,
    $eq,
    $cmp,
    $text,
    $inspectStr,
    $inspectTyped,
    $mathRound,
    $parseF64,
    $encodeUtf8,
    $decodeUtf8,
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
        const msg = rt.panicMessage ?? "panic";
        rt.unwindState = UNWIND_NONE;
        rt.panicMessage = null;
        rt.panicTrace = null;
        return $mkStr(msg);
    },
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
    trunc(rt, x) {
        if (!Number.isFinite(x)) {
            rt.raise("cannot convert non-finite f64 to int");
            return 0n;
        }
        return BigInt(Math.trunc(x));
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
    tupleNew(_rt, len) {
        return $mkTup(new Array(Number(len)).fill($UNIT));
    },
    recordNew(_rt, shape, len) {
        return $mkRec(Number(shape), new Array(Number(len)).fill($UNIT));
    },
    tagNNew(_rt, tagId, len) {
        return $mkSum(Number(tagId), new Array(Number(len)).fill($UNIT));
    },
    ffiSameHandle(_rt, a, b) {
        const va = $unwrapDraft(a);
        const vb = $unwrapDraft(b);
        return ($isRilObj(va) && $isRilObj(vb) && va.k === K_HANDLE && vb.k === K_HANDLE && va.ref === vb.ref);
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
//# sourceMappingURL=vm.js.map
