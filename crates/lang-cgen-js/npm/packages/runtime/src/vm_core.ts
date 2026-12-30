// @ril/runtime/vm_core — Generator-Stack Trampoline VM core, fiber lifecycle, and op registry.

import {
  $clone,
  $cmp,
  $decodeUtf8,
  $draftAbort,
  $draftBegin,
  $draftCommit,
  $draftRead,
  $encodeUtf8,
  $eq,
  $err,
  $inspectStr,
  $inspectTyped,
  $intDiv,
  $intRem,
  $intShl,
  $intShr,
  $isRilObj,
  $mathFma,
  $mathFmaF32,
  $mathRound,
  $mkArr,
  $mkBytes,
  $mkClo,
  $mkCtl,
  $mkMap,
  $mkRec,
  $mkStr,
  $mkSum,
  $mkTup,
  $NONE,
  $ok,
  $parseF64,
  $some,
  $text,
  $UNIT,
  $UNWIND_PROPAGATE,
  $unitTag,
  $unwrapDraft,
  K_ARR,
  K_CLO,
  K_CTL,
  K_STR,
  K_SUM,
  type RilArray,
  type RilBytes,
  type RilClosure,
  type RilDraft,
  type RilGeneratorFn,
  type RilObject,
  type RilRuntimeBase,
  type RilStr,
  type RilSum,
  type RilValue,
  TAG_ERR,
} from "./values.ts";

// Trampoline command ops yielded by generated function* frames
export const OP_CALL = 1 as const;
export const OP_CALL_CLOSURE = 2 as const;
export const OP_CALL_FN_HANDLER = 3 as const;
export const OP_WITH_CTL = 4 as const;
export const OP_PERFORM_CTL = 5 as const;
export const OP_RESUME_CTL = 6 as const;
export const OP_ABORT_CTL = 7 as const;
export const OP_AWAIT = 8 as const;
export const OP_FOREIGN = 9 as const;

// Frame kinds on rt.callStack
const FRAME_FN = 0 as const;
const FRAME_LEAVE_FN_HANDLER = 1 as const;
const FRAME_CTL_PROMPT = 2 as const;
const FRAME_UNWIND_STOP = 3 as const;
const FRAME_CLEANUP_GUARD = 4 as const;

// UnwindState discriminants (matching lang-abi/src/ctl.rs)
export const UNWIND_NONE = 0 as const;
export const UNWIND_PANIC = 1 as const;
export const UNWIND_ABORT = 2 as const;
export const UNWIND_CTL_ABORT = 3 as const;
export const UNWIND_EXIT = 4 as const;
export const UNWIND_OOM = 5 as const;

export type UnwindState =
  | typeof UNWIND_NONE
  | typeof UNWIND_PANIC
  | typeof UNWIND_ABORT
  | typeof UNWIND_CTL_ABORT
  | typeof UNWIND_EXIT
  | typeof UNWIND_OOM;

export interface JsArena {
  readonly id: number;
  cap: number;
  used: number;
  readonly fixed: boolean;
}

export interface JsArenaFrame {
  readonly prevActive: JsArena | null;
  readonly arena: JsArena;
  readonly savedUsed: number;
  readonly freeOnAbort: boolean;
}

export type TypedArrayView =
  | Uint8Array
  | Int8Array
  | Uint16Array
  | Int16Array
  | Uint32Array
  | Int32Array
  | BigUint64Array
  | BigInt64Array
  | Float32Array
  | Float64Array;

export interface RilSysBufEntry {
  readonly elemSize: number;
  readonly elemKind: number;
  len: number;
  typed: TypedArrayView | null;
  values: RilValue[] | null;
  readonly recordWords: number;
  readonly external?: boolean;
}

// HandlerArmKind discriminants (matching lang-abi/src/ctl.rs)
const ARM_FN = 0 as const;
const ARM_CTL_CORO = 1 as const;
const ARM_CTL_TAIL = 2 as const;
const ARM_CTL_ABORT = 3 as const;
const ARM_CTL_TAIL_DIRECT_0 = 4 as const;
const ARM_CTL_TAIL_DIRECT_1 = 5 as const;
const ARM_CTL_TAIL_DIRECT_2 = 6 as const;

const MAX_FRAMES = 50000;

interface ConsoleGlobal {
  readonly console?: { error(msg: string): void };
}

const CONSOLE_GLOBAL: ConsoleGlobal = globalThis as unknown as ConsoleGlobal;

export interface AwaitSignal {
  readonly $rilAwait: true;
  readonly promise: Promise<unknown>;
  readonly onResolve?: (raw: unknown) => RilValue;
  readonly onReject?: (err: unknown) => RilValue;
  readonly cancel?: () => void;
}

export interface StepInput {
  readonly u: boolean;
  readonly v: RilValue | undefined;
}

export interface SuspendedSignal {
  readonly $suspended: true;
}

export interface HandlerArm {
  readonly kind: number;
  readonly closure: RilClosure;
}

export interface HandlerFrame {
  readonly promptId: number;
  readonly arms: Map<number, HandlerArm>;
}

export type CallFrame =
  | {
      readonly kind: typeof FRAME_FN;
      readonly gen: Generator<any, RilValue, StepInput>;
      readonly name: string | null;
      readonly loc: string | null;
    }
  | { readonly kind: typeof FRAME_LEAVE_FN_HANDLER; readonly saved: HandlerFrame[] }
  | { readonly kind: typeof FRAME_CTL_PROMPT; readonly promptId: number; handlerBase: number }
  | { readonly kind: typeof FRAME_UNWIND_STOP }
  | { readonly kind: typeof FRAME_CLEANUP_GUARD };

export interface SuspendedUnwind {
  readonly state: UnwindState;
  readonly panicMessage: string | null;
  readonly panicTrace: string | null;
  readonly exitCode: number;
  readonly ctlAbortTarget: CtlAbortTarget | null;
}

export interface CtlAbortTarget {
  readonly promptId: number;
  readonly closure: RilClosure;
  readonly packedArgs: RilValue;
}

export interface PendingUnwind {
  readonly state: UnwindState;
  readonly msg: string | null;
  readonly exitCode: number;
  readonly err: Error;
}

export interface RilHostAdapter {
  printRaw?(text: string): void;
  eprintRaw?(text: string): void;
  print?(rt: RilRuntime, v: RilValue): RilValue;
  eprint?(rt: RilRuntime, v: RilValue): RilValue;
  readStdinBytes?(rt: RilRuntime): RilValue;
  readStdinLine?(rt: RilRuntime): RilValue;
  readStdinExact?(rt: RilRuntime, count: RilValue): RilValue;
  timeNowMs?(rt: RilRuntime): bigint;
  timeNowNs?(rt: RilRuntime): bigint;
  timeUnixMs?(rt: RilRuntime): bigint;
  timeUnixNs?(rt: RilRuntime): bigint;
  timeLocalOffsetSec?(rt: RilRuntime, unixSeconds: RilValue): bigint;
  timeSleepMs?(rt: RilRuntime, ms: RilValue): RilValue | AwaitSignal;
  envArgs?(rt: RilRuntime): RilValue;
  envVar?(rt: RilRuntime, name: RilValue): RilValue;
  envVars?(rt: RilRuntime): RilValue;
  envCurrentDir?(rt: RilRuntime): RilValue;
  envTempDir?(rt: RilRuntime): RilValue;
  envHomeDir?(rt: RilRuntime): RilValue;
  envExecutablePath?(rt: RilRuntime): RilValue;
  fsReadBytes?(rt: RilRuntime, p: RilValue): RilValue;
  fsWriteBytes?(rt: RilRuntime, p: RilValue, data: RilValue): RilValue;
  fsReadDir?(rt: RilRuntime, p: RilValue): RilValue;
  fsMetadata?(rt: RilRuntime, p: RilValue): RilValue;
  fsCanonicalize?(rt: RilRuntime, p: RilValue): RilValue;
  fsCreateDirAll?(rt: RilRuntime, p: RilValue): RilValue;
  fsRemoveFile?(rt: RilRuntime, p: RilValue): RilValue;
  fsRemoveDirAll?(rt: RilRuntime, p: RilValue): RilValue;
  fsRename?(rt: RilRuntime, from: RilValue, to: RilValue): RilValue;
  fsMakeTempDir?(rt: RilRuntime, prefix: RilValue): RilValue;
  fsReadLink?(rt: RilRuntime, p: RilValue): RilValue;
  fsSymlink?(rt: RilRuntime, target: RilValue, link: RilValue): RilValue;
  fsSync?(rt: RilRuntime, p: RilValue): RilValue;
  fsSetMode?(rt: RilRuntime, p: RilValue, mode: RilValue): RilValue;
  fsSymlinkMetadata?(rt: RilRuntime, p: RilValue): RilValue;
  fsFileOpen?(rt: RilRuntime, p: RilValue, flags: RilValue): RilValue;
  fsFileReadChunk?(rt: RilRuntime, handle: RilValue, maxBytes: RilValue): RilValue;
  fsFileReadAt?(
    rt: RilRuntime,
    handle: RilValue,
    fileOffset: RilValue,
    maxBytes: RilValue,
  ): RilValue;
  fsFileWriteChunk?(rt: RilRuntime, handle: RilValue, data: RilValue): RilValue;
  fsFileWriteAt?(rt: RilRuntime, handle: RilValue, fileOffset: RilValue, data: RilValue): RilValue;
  fsFileSeek?(rt: RilRuntime, handle: RilValue, whence: RilValue, offset: RilValue): RilValue;
  fsFileSetLen?(rt: RilRuntime, handle: RilValue, size: RilValue): RilValue;
  fsFileFlush?(rt: RilRuntime, handle: RilValue): RilValue;
  fsFileSync?(rt: RilRuntime, handle: RilValue): RilValue;
  fsFileMetadata?(rt: RilRuntime, handle: RilValue): RilValue;
  fsFileClose?(rt: RilRuntime, handle: RilValue): RilValue;
  procRun?(
    rt: RilRuntime,
    program: RilValue,
    args: RilValue,
    cwd: RilValue,
    envMap: RilValue,
    clearEnv: RilValue,
    stdin: RilValue,
    timeoutMs: RilValue,
  ): RilValue;
  procExit?(rt: RilRuntime, code: RilValue): RilValue;
  procSpawn?(
    rt: RilRuntime,
    program: RilValue,
    args: RilValue,
    cwd: RilValue,
    envMap: RilValue,
    clearEnv: RilValue,
    stdin: RilValue,
  ): RilValue;
  procWait?(rt: RilRuntime, handle: RilValue, timeoutMs: RilValue): RilValue | AwaitSignal;
  procTryWait?(rt: RilRuntime, handle: RilValue): RilValue;
  procKill?(rt: RilRuntime, handle: RilValue): RilValue;
  procExec?(
    rt: RilRuntime,
    program: RilValue,
    args: RilValue,
    cwd: RilValue,
    envMap: RilValue,
    clearEnv: RilValue,
  ): RilValue;
  procSignalEnter?(rt: RilRuntime): bigint;
  procSignalWait?(rt: RilRuntime, code: RilValue): RilValue | AwaitSignal;
  procSignalExit?(rt: RilRuntime, token: RilValue): RilValue;
  netDnsResolve?(rt: RilRuntime, host: RilValue): RilValue | AwaitSignal;
  netTcpConnect?(rt: RilRuntime, host: RilValue, port: RilValue): RilValue | AwaitSignal;
  netTcpListen?(rt: RilRuntime, host: RilValue, port: RilValue): RilValue | AwaitSignal;
  netTcpListenOpts?(
    rt: RilRuntime,
    host: RilValue,
    port: RilValue,
    reuseAddr: RilValue,
  ): RilValue | AwaitSignal;
  netTcpSetOptions?(
    rt: RilRuntime,
    streamId: RilValue,
    nodelay: RilValue,
    sendBuf: RilValue,
    recvBuf: RilValue,
    keepAliveMs: RilValue,
  ): RilValue;
  netTcpAccept?(rt: RilRuntime, listenerId: RilValue): RilValue | AwaitSignal;
  netTcpRead?(rt: RilRuntime, streamId: RilValue, maxBytes: RilValue): RilValue | AwaitSignal;
  netTcpReadBuf?(
    rt: RilRuntime,
    streamId: RilValue,
    bufHandle: RilValue,
    offset: RilValue,
    count: RilValue,
  ): RilValue | AwaitSignal;
  netTcpWrite?(rt: RilRuntime, streamId: RilValue, data: RilValue): RilValue | AwaitSignal;
  netTcpWriteSlice?(
    rt: RilRuntime,
    streamId: RilValue,
    data: RilValue,
    offset: RilValue,
    count: RilValue,
  ): RilValue | AwaitSignal;
  netTcpSplit?(rt: RilRuntime, streamId: RilValue): RilValue;
  netTcpReunite?(rt: RilRuntime, readerId: RilValue, writerId: RilValue): boolean;
  netTcpShutdown?(rt: RilRuntime, streamId: RilValue, how: RilValue): RilValue;
  netTcpClose?(rt: RilRuntime, streamId: RilValue): RilValue;
  netTcpCloseReader?(rt: RilRuntime, readerId: RilValue): RilValue;
  netTcpCloseWriter?(rt: RilRuntime, writerId: RilValue): RilValue;
  netTcpListenerClose?(rt: RilRuntime, listenerId: RilValue): RilValue;
  netTcpLocalAddr?(rt: RilRuntime, listenerId: RilValue): RilValue;
  netTcpStreamLocalAddr?(rt: RilRuntime, streamId: RilValue): RilValue;
  netTcpStreamPeerAddr?(rt: RilRuntime, streamId: RilValue): RilValue;
  netUdpBind?(rt: RilRuntime, host: RilValue, port: RilValue): RilValue | AwaitSignal;
  netUdpSendTo?(
    rt: RilRuntime,
    sockId: RilValue,
    data: RilValue,
    host: RilValue,
    port: RilValue,
  ): RilValue | AwaitSignal;
  netUdpRecvFrom?(rt: RilRuntime, sockId: RilValue, maxBytes: RilValue): RilValue | AwaitSignal;
  netUdpClose?(rt: RilRuntime, sockId: RilValue): RilValue;
  netUdpLocalAddr?(rt: RilRuntime, sockId: RilValue): RilValue;
  netUnixConnect?(rt: RilRuntime, p: RilValue): RilValue | AwaitSignal;
  netUnixListen?(rt: RilRuntime, p: RilValue): RilValue | AwaitSignal;
  netUnixAccept?(rt: RilRuntime, listenerId: RilValue): RilValue | AwaitSignal;
  netUnixRead?(rt: RilRuntime, streamId: RilValue, maxBytes: RilValue): RilValue | AwaitSignal;
  netUnixWrite?(rt: RilRuntime, streamId: RilValue, data: RilValue): RilValue | AwaitSignal;
  netUnixClose?(rt: RilRuntime, streamId: RilValue): RilValue;
  netUnixListenerClose?(rt: RilRuntime, listenerId: RilValue): RilValue;
  testIndex?(rt: RilRuntime): bigint;
}

export interface RilRuntimeOptions {
  readonly tagNames?: string[];
  readonly recordShapes?: [string, boolean][][];
  readonly rodata?: Uint8Array[];
  readonly host?: RilHostAdapter;
}

export interface RilFiber {
  readonly callStack: CallFrame[];
  readonly handlerStack: HandlerFrame[];
  readonly detachedHandlers: HandlerFrame[][];
  unwindState: UnwindState;
  panicMessage: string | null;
  panicTrace: string | null;
  exitCode: number;
  ctlAbortTarget: CtlAbortTarget | null;
  readonly suspendedUnwinds: SuspendedUnwind[];
  readonly activeDrafts: Map<RilObject, RilDraft>;
  activeCancel: (() => void) | null;
  onCancelResolve: (() => void) | null;
  cancelled: boolean;
  simCtx: unknown;
  simRunnable: boolean;
}

export function createFiber(): RilFiber {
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

export interface RilChannelEntry {
  readonly cap: number;
  readonly buf: [RilValue, boolean][];
  txClosed: boolean;
  rxClosed: boolean;
  readonly sendWaiters: unknown[];
  readonly recvWaiters: unknown[];
}

export interface ConcHooks {
  onFiberCancel(fiber: RilFiber): void;
  onFiberRunnable(fiber: RilFiber): void;
  onFiberParkedOrDone(fiber: RilFiber): void;
  wakeOneChanWaiter(list: unknown[]): void;
  wakeAllChanWaiters(list: unknown[]): void;
  waitChanSend(
    rt: RilRuntime,
    ch: RilChannelEntry,
    val: RilValue,
    isNew: boolean,
  ): RilValue | AwaitSignal;
  waitChanRecv(
    rt: RilRuntime,
    ch: RilChannelEntry,
    outBuf: RilValue[],
    isRecvNew: boolean,
  ): RilValue | AwaitSignal;
}

export type ArenaChargeHook = (rt: RilRuntime, arr: RilArray) => boolean;

let concHooks: ConcHooks | null = null;
let arenaChargeHook: ArenaChargeHook | null = null;

export function registerConcHooks(hooks: ConcHooks): void {
  concHooks = hooks;
}

export function getConcHooks(): ConcHooks | null {
  return concHooks;
}

export function registerArenaChargeHook(hook: ArenaChargeHook): void {
  arenaChargeHook = hook;
}

export function chargeArenaArrayPush(rt: RilRuntime, arr: RilArray): boolean {
  return arenaChargeHook ? arenaChargeHook(rt, arr) : true;
}

export function cloneFiberHandlers(rt: RilRuntime, child: RilFiber): void {
  const parentStack = rt.activeFiber.handlerStack;
  for (let i = 0; i < parentStack.length; i++) {
    const frame = parentStack[i]!;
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

export function cancelFiber(rt: RilRuntime, fiber: RilFiber): void {
  if (fiber.cancelled) return;
  fiber.cancelled = true;
  if (concHooks) concHooks.onFiberCancel(fiber);
  const cancel = fiber.activeCancel;
  fiber.activeCancel = null;
  if (cancel) {
    try {
      cancel();
    } catch {
      // Ignore secondary cleanup errors during cancellation.
    }
  }
  if (fiber.callStack.length > 0) {
    fiber.unwindState = UNWIND_ABORT;
    drive(rt, null, { u: true, v: undefined }, 0, fiber);
  }
  const finish = fiber.onCancelResolve;
  fiber.onCancelResolve = null;
  if (finish) finish();
  if (concHooks) concHooks.onFiberParkedOrDone(fiber);
}

export interface RilRuntime extends RilRuntimeBase {
  readonly tagNames: string[];
  readonly recordShapes: [string, boolean][][];
  readonly rodata: Uint8Array[];
  readonly host: RilHostAdapter;
  activeFiber: RilFiber;
  readonly callStack: CallFrame[];
  readonly handlerStack: HandlerFrame[];
  readonly detachedHandlers: HandlerFrame[][];
  unwindState: UnwindState;
  panicMessage: string | null;
  panicTrace: string | null;
  exitCode: number;
  ctlAbortTarget: CtlAbortTarget | null;
  readonly suspendedUnwinds: SuspendedUnwind[];
  readonly activeDrafts: Map<RilObject, RilDraft>;
  nextPromptId: number;
  readonly sharedProxies: WeakMap<object, unknown>;
  readonly arenas: Map<number, JsArena>;
  readonly arenaFrames: Map<number, JsArenaFrame>;
  nextArenaId: number;
  activeArena: JsArena | null;
  readonly atomics: Map<number, bigint>;
  readonly sysBufs: Map<number, RilSysBufEntry>;
  readonly mutexes: Map<number, { val: RilValue; locked: boolean }>;
  readonly channels: Map<number, RilChannelEntry>;
  readonly sharedCells: Map<number, RilValue>;
  nextSyncId: number;
  raise(message: string): void;
  setExit(code: number | bigint): void;
  enterCleanup(): void;
  leaveCleanup(): void;
  saveUnwind(): SuspendedUnwind;
  restoreUnwind(saved: SuspendedUnwind): void;
  formatStackTrace(): string;
}

export class RilAbortError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "RilAbortError";
  }
}

export function createRuntime(options: RilRuntimeOptions = {}): RilRuntime {
  const rootFiber = createFiber();
  const rt: RilRuntime = {
    tagNames: options.tagNames ?? [],
    recordShapes: options.recordShapes ?? [],
    rodata: options.rodata ?? [],
    host: options.host ?? {},
    activeFiber: rootFiber,
    get callStack(): CallFrame[] {
      return this.activeFiber.callStack;
    },
    get handlerStack(): HandlerFrame[] {
      return this.activeFiber.handlerStack;
    },
    get detachedHandlers(): HandlerFrame[][] {
      return this.activeFiber.detachedHandlers;
    },
    get unwindState(): UnwindState {
      return this.activeFiber.unwindState;
    },
    set unwindState(v: UnwindState) {
      this.activeFiber.unwindState = v;
    },
    get panicMessage(): string | null {
      return this.activeFiber.panicMessage;
    },
    set panicMessage(v: string | null) {
      this.activeFiber.panicMessage = v;
    },
    get panicTrace(): string | null {
      return this.activeFiber.panicTrace;
    },
    set panicTrace(v: string | null) {
      this.activeFiber.panicTrace = v;
    },
    get exitCode(): number {
      return this.activeFiber.exitCode;
    },
    set exitCode(v: number) {
      this.activeFiber.exitCode = v;
    },
    get ctlAbortTarget(): CtlAbortTarget | null {
      return this.activeFiber.ctlAbortTarget;
    },
    set ctlAbortTarget(v: CtlAbortTarget | null) {
      this.activeFiber.ctlAbortTarget = v;
    },
    get suspendedUnwinds(): SuspendedUnwind[] {
      return this.activeFiber.suspendedUnwinds;
    },
    get activeDrafts(): Map<RilObject, RilDraft> {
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
    raise(message: string): void {
      const f = this.activeFiber;
      if (
        f.unwindState === UNWIND_PANIC ||
        f.suspendedUnwinds.some((s) => s.state === UNWIND_PANIC)
      ) {
        throw new RilAbortError(`double panic during unwind: ${message}`);
      }
      f.unwindState = UNWIND_PANIC;
      f.panicMessage = String(message);
      f.panicTrace = this.formatStackTrace();
    },
    setExit(code: number | bigint): void {
      const f = this.activeFiber;
      f.unwindState = UNWIND_EXIT;
      f.exitCode = Number(code);
    },
    enterCleanup(): void {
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
    leaveCleanup(): void {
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
    saveUnwind(): SuspendedUnwind {
      const f = this.activeFiber;
      const saved: SuspendedUnwind = {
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
    restoreUnwind(saved: SuspendedUnwind): void {
      const f = this.activeFiber;
      f.unwindState = saved.state;
      f.panicMessage = saved.panicMessage;
      f.panicTrace = saved.panicTrace;
      f.exitCode = saved.exitCode;
      f.ctlAbortTarget = saved.ctlAbortTarget;
    },
    formatStackTrace(): string {
      const stack = this.activeFiber.callStack;
      const lines: string[] = [];
      for (let i = stack.length - 1; i >= 0; i--) {
        const f = stack[i]!;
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

function findHandler(
  rt: RilRuntime,
  opId: number | bigint,
): { idx: number; frame: HandlerFrame; arm: HandlerArm } | null {
  const key = Number(opId);
  for (let i = rt.handlerStack.length - 1; i >= 0; i--) {
    const frame = rt.handlerStack[i]!;
    const arm = frame.arms.get(key);
    if (arm) return { idx: i, frame, arm };
  }
  return null;
}

function decodeArmEntries(rawEntries: RilValue): Map<number, HandlerArm> {
  const arr = $unwrapDraft(rawEntries);
  const arms = new Map<number, HandlerArm>();
  if (!$isRilObj(arr) || arr.k !== K_ARR) return arms;
  const e = arr.e;
  for (let i = 0; i + 2 < e.length; i += 3) {
    const opId = Number(e[i]);
    const kindRaw = e[i + 1];
    const fnClo = e[i + 2] as RilClosure;
    const kind = typeof kindRaw === "boolean" ? (kindRaw ? ARM_CTL_CORO : ARM_FN) : Number(kindRaw);
    arms.set(opId, { kind, closure: fnClo });
  }
  return arms;
}

// @ril-section: CTL
function shiftPromptBases(callFrames: CallFrame[], newBase: number): void {
  const first = callFrames[0];
  if (!first || first.kind !== FRAME_CTL_PROMPT) return;
  const delta = newBase - first.handlerBase;
  if (delta === 0) return;
  for (const frame of callFrames) {
    if (frame.kind === FRAME_CTL_PROMPT) frame.handlerBase += delta;
  }
}

// @ril-end-section

function isAwaitSignal(v: unknown): v is AwaitSignal {
  return v !== null && typeof v === "object" && "$rilAwait" in v && (v as AwaitSignal).$rilAwait;
}

export type OnAwaitCallback = (
  promise: Promise<unknown>,
  onResolve: ((raw: unknown) => RilValue) | undefined,
  onReject: ((err: unknown) => RilValue) | undefined,
  cancel?: () => void,
) => SuspendedSignal;

// --- Core synchronous/async trampoline driver ---
export function drive(
  rt: RilRuntime,
  onAwait: OnAwaitCallback | null,
  initialInput: StepInput = { u: false, v: undefined },
  stopDepth = 0,
  fiber: RilFiber = rt.activeFiber,
): StepInput | SuspendedSignal {
  const prevFiber = rt.activeFiber;
  rt.activeFiber = fiber;
  try {
    let input: StepInput = initialInput;
    while (fiber.callStack.length > stopDepth) {
      if (fiber.callStack.length > MAX_FRAMES) {
        throw new RilAbortError("Ril call stack limit exceeded (@abort)");
      }
      const top = fiber.callStack[fiber.callStack.length - 1]!;

      if (top.kind !== FRAME_FN) {
        fiber.callStack.pop();
        if (top.kind === FRAME_LEAVE_FN_HANDLER) {
          if (top.saved.length > 0) fiber.handlerStack.push(...top.saved);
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
          if (
            input.u &&
            fiber.unwindState === UNWIND_CTL_ABORT &&
            fiber.ctlAbortTarget &&
            fiber.ctlAbortTarget.promptId === top.promptId
          ) {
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
        if ((step.value as unknown) === $UNWIND_PROPAGATE || fiber.unwindState !== UNWIND_NONE) {
          input = { u: true, v: undefined };
        } else {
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
          const fn = cmd.fn as RilGeneratorFn;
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
          const body = $unwrapDraft(cmd.body) as RilClosure;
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
          const rawArgs: RilValue[] = cmd.args;
          const packArgs = (): RilValue => {
            if (cmd.packed) return rawArgs[0] ?? $UNIT;
            if (rawArgs.length === 0) return $UNIT;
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
          } else if (arm.kind === ARM_CTL_TAIL_DIRECT_1) {
            const detached = fiber.handlerStack.splice(idx);
            fiber.callStack.push({ kind: FRAME_LEAVE_FN_HANDLER, saved: detached });
            fiber.callStack.push({
              kind: FRAME_FN,
              gen: clo.fn(rt, clo.env, rawArgs[0]!, $UNIT),
              name: "ctl_tail1",
              loc: null,
            });
            input = { u: false, v: undefined };
          } else if (arm.kind === ARM_CTL_TAIL_DIRECT_2) {
            const detached = fiber.handlerStack.splice(idx);
            fiber.callStack.push({ kind: FRAME_LEAVE_FN_HANDLER, saved: detached });
            fiber.callStack.push({
              kind: FRAME_FN,
              gen: clo.fn(rt, clo.env, rawArgs[0]!, rawArgs[1]!, $UNIT),
              name: "ctl_tail2",
              loc: null,
            });
            input = { u: false, v: undefined };
          } else if (arm.kind === ARM_CTL_TAIL) {
            const detached = fiber.handlerStack.splice(idx);
            fiber.callStack.push({ kind: FRAME_LEAVE_FN_HANDLER, saved: detached });
            fiber.callStack.push({
              kind: FRAME_FN,
              gen: clo.fn(rt, clo.env, packArgs(), $UNIT),
              name: "ctl_tail",
              loc: null,
            });
            input = { u: false, v: undefined };
          } else if (arm.kind === ARM_CTL_ABORT) {
            fiber.unwindState = UNWIND_CTL_ABORT;
            fiber.ctlAbortTarget = {
              promptId: frame.promptId,
              closure: clo,
              packedArgs: packArgs(),
            };
            input = { u: true, v: undefined };
          } else {
            let promptCallIdx = -1;
            for (let j = fiber.callStack.length - 1; j >= 0; j--) {
              const cf = fiber.callStack[j]!;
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
  } finally {
    rt.activeFiber = prevFiber;
  }
}

export function runSync(
  rt: RilRuntime,
  fn: RilGeneratorFn,
  env: RilValue,
  args: RilValue[],
  fiber: RilFiber = createFiber(),
): RilValue {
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

export function runAsync(
  rt: RilRuntime,
  fn: RilGeneratorFn,
  env: RilValue,
  args: RilValue[],
  fiber: RilFiber = createFiber(),
  stopDepth: number = fiber.callStack.length,
  onSettled?: (val: RilValue) => void,
): Promise<RilValue> {
  fiber.callStack.push({
    kind: FRAME_FN,
    gen: fn(rt, env, ...args),
    name: fn.$rilName ?? fn.name,
    loc: fn.$rilLoc ?? null,
  });
  return new Promise<RilValue>((resolve, reject) => {
    let settled = false;
    const finishOk = (v: RilValue): void => {
      if (settled) return;
      settled = true;
      fiber.onCancelResolve = null;
      if (onSettled) onSettled(v);
      if (concHooks) concHooks.onFiberParkedOrDone(fiber);
      resolve(v);
    };
    const finishErr = (e: unknown): void => {
      if (settled) return;
      settled = true;
      fiber.onCancelResolve = null;
      if (onSettled) onSettled($UNIT);
      if (concHooks) concHooks.onFiberParkedOrDone(fiber);
      reject(e);
    };
    fiber.onCancelResolve = () => finishOk($UNIT);
    function pump(nextInput: StepInput): void {
      if (fiber.cancelled) {
        finishOk($UNIT);
        return;
      }
      if (concHooks) concHooks.onFiberRunnable(fiber);
      try {
        const res = drive(
          rt,
          (promise, onResolve, onReject, cancel): SuspendedSignal => {
            fiber.activeCancel = cancel ?? null;
            if (concHooks) concHooks.onFiberParkedOrDone(fiber);
            Promise.resolve(promise).then(
              (raw) => {
                fiber.activeCancel = null;
                if (fiber.cancelled) {
                  finishOk($UNIT);
                  return;
                }
                if (concHooks) concHooks.onFiberRunnable(fiber);
                try {
                  const prevFiber = rt.activeFiber;
                  rt.activeFiber = fiber;
                  let v: RilValue;
                  try {
                    v = onResolve ? onResolve(raw) : (raw as RilValue);
                  } finally {
                    rt.activeFiber = prevFiber;
                  }
                  pump({ u: fiber.unwindState !== UNWIND_NONE, v });
                } catch (e) {
                  finishErr(e);
                }
              },
              (err) => {
                fiber.activeCancel = null;
                if (fiber.cancelled) {
                  finishOk($UNIT);
                  return;
                }
                if (concHooks) concHooks.onFiberRunnable(fiber);
                try {
                  const prevFiber = rt.activeFiber;
                  rt.activeFiber = fiber;
                  let v: RilValue;
                  try {
                    if (onReject) {
                      v = onReject(err);
                    } else {
                      rt.raise(String(err));
                      v = $UNIT;
                    }
                  } finally {
                    rt.activeFiber = prevFiber;
                  }
                  pump({ u: fiber.unwindState !== UNWIND_NONE, v });
                } catch (e) {
                  finishErr(e);
                }
              },
            );
            return { $suspended: true };
          },
          nextInput,
          stopDepth,
          fiber,
        );
        if ("$suspended" in res) return;
        finishOk(res.v ?? $UNIT);
      } catch (e) {
        finishErr(e);
      }
    }
    pump({ u: false, v: undefined });
  });
}

export interface RilRuntimeOps {
  readonly $UNIT: typeof $UNIT;
  readonly $NONE: RilSum;
  readonly $some: typeof $some;
  readonly $ok: typeof $ok;
  readonly $err: typeof $err;
  readonly $mkStr: typeof $mkStr;
  readonly $mkBytes: typeof $mkBytes;
  readonly $mkRec: typeof $mkRec;
  readonly $mkTup: typeof $mkTup;
  readonly $mkArr: typeof $mkArr;
  readonly $mkMap: typeof $mkMap;
  readonly $mkSum: typeof $mkSum;
  readonly $mkClo: typeof $mkClo;
  readonly $unitTag: typeof $unitTag;
  readonly $draftBegin: typeof $draftBegin;
  readonly $draftRead: typeof $draftRead;
  readonly $draftCommit: typeof $draftCommit;
  readonly $draftAbort: typeof $draftAbort;
  readonly $clone: typeof $clone;
  readonly $eq: typeof $eq;
  readonly $cmp: typeof $cmp;
  readonly $text: typeof $text;
  readonly $inspectStr: typeof $inspectStr;
  readonly $inspectTyped: typeof $inspectTyped;
  readonly $mathRound: typeof $mathRound;
  readonly $parseF64: typeof $parseF64;
  readonly $encodeUtf8: typeof $encodeUtf8;
  readonly $decodeUtf8: typeof $decodeUtf8;
  readonly $intShl: typeof $intShl;
  readonly $intShr: typeof $intShr;
  readonly $intDiv: typeof $intDiv;
  readonly $intRem: typeof $intRem;
  panic(rt: RilRuntime, msg: RilValue): RilValue;
  panicTake(rt: RilRuntime): RilValue;
  sysArenaNew(rt: RilRuntime, cap: RilValue): bigint;
  sysArenaUsed(rt: RilRuntime, handle: RilValue): bigint;
  sysArenaCap(rt: RilRuntime, handle: RilValue): bigint;
  sysArenaFree(rt: RilRuntime, handle: RilValue): RilValue;
  arenaScopeEnter(rt: RilRuntime, handle: RilValue): bigint;
  arenaFixedEnter(rt: RilRuntime, backing: RilValue): bigint;
  arenaScopedEnter(rt: RilRuntime, cap: RilValue): bigint;
  arenaScopeAbort(rt: RilRuntime, token: RilValue): RilValue;
  arenaScopeExit(rt: RilRuntime, token: RilValue, retVal: RilValue): RilValue;
  arenaCurrent(rt: RilRuntime): bigint;
  arenaInRegionEnter(rt: RilRuntime, token: RilValue): bigint;
  arenaInRegionExit(rt: RilRuntime, savedPrev: RilValue): RilValue;
  arenaTakeOom(rt: RilRuntime): boolean;
  arenaArrayNew(rt: RilRuntime, cap: RilValue, elemSize: number): RilValue;
  arenaRawArrayNew(rt: RilRuntime, elemKind: RilValue, cap: RilValue): RilValue;
  arenaRecordNew(rt: RilRuntime, shape: RilValue, len: RilValue): RilValue;
  arenaTupleNew(rt: RilRuntime, len: RilValue): RilValue;
  arenaTagNew(rt: RilRuntime, tagId: RilValue, len: RilValue): RilValue;
  len(rt: RilRuntime, val: RilValue): bigint;
  concat(rt: RilRuntime, a: RilValue, b: RilValue): RilStr;
  concatMany(rt: RilRuntime, arr: RilValue): RilStr;
  strStartsWith(rt: RilRuntime, s: RilValue, p: RilValue): boolean;
  strEndsWith(rt: RilRuntime, s: RilValue, p: RilValue): boolean;
  strContains(rt: RilRuntime, s: RilValue, n: RilValue): boolean;
  strIndexOf(rt: RilRuntime, s: RilValue, n: RilValue): RilSum;
  strLastIndexOf(rt: RilRuntime, s: RilValue, n: RilValue): RilSum;
  strTrim(rt: RilRuntime, s: RilValue): RilStr;
  strTrimStart(rt: RilRuntime, s: RilValue): RilStr;
  strTrimEnd(rt: RilRuntime, s: RilValue): RilStr;
  strSplit(rt: RilRuntime, s: RilValue, sep: RilValue): RilArray;
  strReplace(rt: RilRuntime, s: RilValue, from: RilValue, to: RilValue): RilStr;
  strJoin(rt: RilRuntime, arr: RilValue, sep: RilValue): RilStr;
  strRepeat(rt: RilRuntime, s: RilValue, count: RilValue): RilStr;
  strToAsciiLower(rt: RilRuntime, s: RilValue): RilStr;
  strToAsciiUpper(rt: RilRuntime, s: RilValue): RilStr;
  strScalars(rt: RilRuntime, s: RilValue): RilArray;
  strFromScalars(rt: RilRuntime, arr: RilValue): RilSum;
  strAt(rt: RilRuntime, s: RilValue, i: RilValue): bigint;
  bytesFromArray(rt: RilRuntime, arr: RilValue): RilSum;
  bytesFromU8(rt: RilRuntime, arr: RilValue): RilBytes;
  bytesCopySlice(
    rt: RilRuntime,
    dst: RilValue,
    dstOff: RilValue,
    src: RilValue,
    srcOff: RilValue,
    count: RilValue,
  ): RilValue;
  bytesFromSlice(rt: RilRuntime, src: RilValue, offset: RilValue, count: RilValue): RilBytes;
  bytesExtendSlice(
    rt: RilRuntime,
    dst: RilValue,
    src: RilValue,
    offset: RilValue,
    count: RilValue,
  ): RilValue;
  bytesExtendStr(rt: RilRuntime, dst: RilValue, text: RilValue): RilValue;
  bytesConcatAll(rt: RilRuntime, arr: RilValue): RilBytes;
  bytesSliceUtf8(rt: RilRuntime, data: RilValue, lo: RilValue, hi: RilValue): RilStr;
  bytesToHex(rt: RilRuntime, data: RilValue): RilStr;
  bytesFromHex(rt: RilRuntime, hex: RilValue): RilSum;
  parseIntRadix(rt: RilRuntime, text: RilValue, radix: RilValue): RilSum;
  formatIntRadix(rt: RilRuntime, value: RilValue, radix: RilValue): RilStr;
  arrayGet(rt: RilRuntime, arr: RilValue, idx: RilValue): RilValue;
  arraySet(rt: RilRuntime, arr: RilValue, idx: RilValue, val: RilValue): RilValue;
  arrayPush(rt: RilRuntime, arr: RilValue, val: RilValue): RilValue;
  arrayPop(rt: RilRuntime, arr: RilValue): RilSum;
  arrayTruncate(rt: RilRuntime, arr: RilValue, newLen: RilValue): RilValue;
  arraySwap(rt: RilRuntime, arr: RilValue, i: RilValue, j: RilValue): RilValue;
  arrayReverse(rt: RilRuntime, arr: RilValue): RilValue;
  arraySort(rt: RilRuntime, arr: RilValue): RilValue;
  recordGet(rt: RilRuntime, rec: RilValue, idx: RilValue): RilValue;
  recordSet(rt: RilRuntime, rec: RilValue, idx: RilValue, val: RilValue): RilValue;
  mapReplace(rt: RilRuntime, m: RilValue, k: RilValue, v: RilValue): RilSum;
  mapRemove(rt: RilRuntime, m: RilValue, k: RilValue): RilSum;
  mapPopEntry(rt: RilRuntime, m: RilValue): RilSum;
  mapContains(rt: RilRuntime, m: RilValue, k: RilValue): boolean;
  mapKeys(rt: RilRuntime, m: RilValue): RilArray;
  mapEntries(rt: RilRuntime, m: RilValue): RilArray;
  mapKeyAt(rt: RilRuntime, m: RilValue, pos: RilValue): RilValue;
  iterAt(rt: RilRuntime, col: RilValue, pos: RilValue): RilValue;
  load(rt: RilRuntime, target: RilValue, key: RilValue): RilValue;
  store(rt: RilRuntime, target: RilValue, key: RilValue, val: RilValue): RilValue;
  safeLoad(rt: RilRuntime, target: RilValue, key: RilValue): RilSum;
  safeMember(rt: RilRuntime, opt: RilValue, key: RilValue): RilSum;
  slice(
    rt: RilRuntime,
    target: RilValue,
    start: RilValue,
    end: RilValue,
    inclusive: boolean,
    safe: boolean,
  ): RilValue;
  isTagId(rt: RilRuntime, val: RilValue, tagId: RilValue): boolean;
  handlerPushFn(rt: RilRuntime, opId: RilValue, clo: RilValue): RilValue;
  handlerPushFnFrame(rt: RilRuntime, entries: RilValue): RilValue;
  handlerPop(rt: RilRuntime): RilValue;
  handlerEnterFn(rt: RilRuntime, opId: RilValue): RilValue;
  handlerLeaveFn(rt: RilRuntime): RilValue;
  trunc(rt: RilRuntime, x: number): bigint;
  closure(rt: RilRuntime, fn: RilGeneratorFn, arity: RilValue, env: RilValue): RilClosure;
  closureAddress(rt: RilRuntime, clo: RilValue, expectedArity: RilValue): RilGeneratorFn | null;
  closureEnvironment(rt: RilRuntime, clo: RilValue): RilValue;
  tupleNew(rt: RilRuntime, len: RilValue): RilValue;
  recordNew(rt: RilRuntime, shape: RilValue, len: RilValue): RilValue;
  tagNNew(rt: RilRuntime, tagId: RilValue, len: RilValue): RilValue;
  ffiSameHandle(rt: RilRuntime, a: RilValue, b: RilValue): boolean;
  arraySplitView(rt: RilRuntime, arr: RilValue, offset: RilValue, len: RilValue): RilValue;
  arraySplitCommit(rt: RilRuntime, arr: RilValue, view: RilValue, offset: RilValue): RilValue;
  sliceViewFromBytes(rt: RilRuntime, bytesVal: RilValue): RilValue;
  sliceViewFromSysBuf(rt: RilRuntime, handle: RilValue): RilValue;
  atomicInitStack(rt: RilRuntime, slot: RilValue, rawInit: RilValue, bits?: number): bigint;
  atomicAlloc(rt: RilRuntime, rawInit: RilValue, bits?: number): bigint;
  atomicFree(rt: RilRuntime, handle: RilValue): RilValue;
  atomicLoad(rt: RilRuntime, handle: RilValue, ord: RilValue, bits?: number): bigint;
  atomicStore(
    rt: RilRuntime,
    handle: RilValue,
    val: RilValue,
    ord: RilValue,
    bits?: number,
  ): RilValue;
  atomicSwap(rt: RilRuntime, handle: RilValue, val: RilValue, ord: RilValue, bits?: number): bigint;
  atomicFetchAdd(
    rt: RilRuntime,
    handle: RilValue,
    delta: RilValue,
    ord: RilValue,
    bits?: number,
  ): bigint;
  atomicFetchSub(
    rt: RilRuntime,
    handle: RilValue,
    delta: RilValue,
    ord: RilValue,
    bits?: number,
  ): bigint;
  atomicCas(
    rt: RilRuntime,
    handle: RilValue,
    expected: RilValue,
    desired: RilValue,
    ord: RilValue,
    outPrev: RilValue[],
    bits?: number,
  ): boolean;
  mutexNew(rt: RilRuntime, initVal: RilValue, payloadBytes: RilValue): bigint;
  mutexLock(rt: RilRuntime, handle: RilValue): RilValue;
  mutexTryLock(rt: RilRuntime, handle: RilValue, outVal: RilValue[]): boolean;
  mutexUnlock(rt: RilRuntime, handle: RilValue): RilValue;
  mutexSet(rt: RilRuntime, handle: RilValue, val: RilValue): RilValue;
  mutexFree(rt: RilRuntime, handle: RilValue): RilValue;
  chanNew(rt: RilRuntime, cap: RilValue, elemBytes: RilValue): bigint;
  chanSend(
    rt: RilRuntime,
    handle: RilValue,
    val: RilValue,
    modeFlags: RilValue,
  ): RilValue | AwaitSignal;
  chanRecv(
    rt: RilRuntime,
    handle: RilValue,
    outBuf: RilValue[],
    modeFlags: RilValue,
  ): RilValue | AwaitSignal;
  chanCloseTx(rt: RilRuntime, handle: RilValue): RilValue;
  chanCloseRx(rt: RilRuntime, handle: RilValue): RilValue;
  sharedCellNew(rt: RilRuntime, init: RilValue): bigint;
  sharedCellLoad(rt: RilRuntime, handle: RilValue): RilValue;
  sharedCellStore(rt: RilRuntime, handle: RilValue, val: RilValue): RilValue;
  sharedCellCas(rt: RilRuntime, handle: RilValue, expected: RilValue, next: RilValue): boolean;
  concSimEnter(rt: RilRuntime, seed: RilValue, startMs: RilValue): bigint;
  concSimExit(rt: RilRuntime, prev: RilValue): RilValue;
  concHostEnter(rt: RilRuntime): bigint;
  concHostExit(rt: RilRuntime, prev: RilValue): RilValue;
  concClockMs(rt: RilRuntime): bigint;
  concClockNs(rt: RilRuntime): bigint;
  concSleepMs(rt: RilRuntime, ms: RilValue): RilValue | AwaitSignal;
  concYield(rt: RilRuntime): RilValue | AwaitSignal;
  concScopeEnter(rt: RilRuntime): bigint;
  concScopeExit(rt: RilRuntime, scopeId: RilValue): RilValue;
  concSpawn(rt: RilRuntime, scopeId: RilValue, taskClo: RilValue): bigint;
  concJoin(rt: RilRuntime, taskId: RilValue): RilValue | AwaitSignal;
  concRace(
    rt: RilRuntime,
    firstClo: RilValue,
    secondClo: RilValue,
    outSlot: RilValue[],
  ): RilValue | AwaitSignal;
  concRaceAny(rt: RilRuntime, tasksArr: RilValue, outSlot: RilValue[]): RilValue | AwaitSignal;
  concBlocking(rt: RilRuntime, workClo: RilValue): RilValue | AwaitSignal;
  concNotifyNew(rt: RilRuntime): bigint;
  concNotifyEpoch(rt: RilRuntime, handle: RilValue): bigint;
  concNotifyNotifyAll(rt: RilRuntime, handle: RilValue): RilValue;
  concNotifyWaitSince(rt: RilRuntime, handle: RilValue, since: RilValue): RilValue | AwaitSignal;
  concNotifyClose(rt: RilRuntime, handle: RilValue): RilValue;
  sysBufAlloc(
    rt: RilRuntime,
    count: RilValue,
    init: RilValue,
    elemSize: RilValue,
    elemKind: RilValue,
  ): bigint;
  sysBufAllocF64(rt: RilRuntime, count: RilValue, init: RilValue): bigint;
  sysBufFree(rt: RilRuntime, handle: RilValue): RilValue;
  sysBufLen(rt: RilRuntime, handle: RilValue): bigint;
  sysBufGet(rt: RilRuntime, handle: RilValue, idx: RilValue): RilValue;
  sysBufSet(rt: RilRuntime, handle: RilValue, idx: RilValue, val: RilValue): RilValue;
  sysBufGetF64(rt: RilRuntime, handle: RilValue, idx: RilValue): number;
  sysBufSetF64(rt: RilRuntime, handle: RilValue, idx: RilValue, val: RilValue): RilValue;
  sysBufGetWord(rt: RilRuntime, handle: RilValue, idx: RilValue, wordIdx: RilValue): RilValue;
  sysBufGetWordF64(rt: RilRuntime, handle: RilValue, idx: RilValue, wordIdx: RilValue): number;
  sysBufSetWord(
    rt: RilRuntime,
    handle: RilValue,
    idx: RilValue,
    wordIdx: RilValue,
    val: RilValue,
  ): RilValue;
  sysBufFill(rt: RilRuntime, handle: RilValue, val: RilValue): RilValue;
  sysBufFillF64(rt: RilRuntime, handle: RilValue, val: RilValue): RilValue;
  sysBufCopyFrom(
    rt: RilRuntime,
    dst: RilValue,
    dstOff: RilValue,
    src: RilValue,
    srcOff: RilValue,
    count: RilValue,
  ): boolean;
  sysBufCopyWithin(
    rt: RilRuntime,
    handle: RilValue,
    srcOff: RilValue,
    dstOff: RilValue,
    count: RilValue,
  ): boolean;
  sysBufEqual(rt: RilRuntime, a: RilValue, b: RilValue): boolean;
  sysBufResize(rt: RilRuntime, handle: RilValue, newLen: RilValue, fill: RilValue): boolean;
  sysBufResizeF64(rt: RilRuntime, handle: RilValue, newLen: RilValue, fill: RilValue): boolean;
  sysBufSplitView(rt: RilRuntime, handle: RilValue, offset: RilValue, len: RilValue): bigint;
  sysBufSplitCommit(rt: RilRuntime, parent: RilValue, view: RilValue, offset: RilValue): RilValue;
  sysRandomFill(rt: RilRuntime, dst: RilValue): RilValue;
  sysStrCopyBytes(rt: RilRuntime, dst: RilValue, text: RilValue): bigint;
  sysFormatF64(rt: RilRuntime, dst: RilValue, x: number): bigint;
  sysFormatF32(rt: RilRuntime, dst: RilValue, x: number): bigint;
  finish(rt: RilRuntime, value: RilValue): number;
}

export const $ops: RilRuntimeOps = {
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
  panic(rt: RilRuntime, msg: RilValue): RilValue {
    const s = $unwrapDraft(msg);
    rt.raise($isRilObj(s) && s.k === K_STR ? s.s : String(s));
    return $UNIT;
  },
  panicTake(rt: RilRuntime): RilValue {
    if (rt.unwindState !== UNWIND_PANIC) {
      return $UNIT;
    }
    const msg = rt.panicMessage ?? "panic";
    rt.unwindState = UNWIND_NONE;
    rt.panicMessage = null;
    rt.panicTrace = null;
    return $mkStr(msg);
  },

  isTagId(_rt: RilRuntime, val: RilValue, tagId: RilValue): boolean {
    const v = $unwrapDraft(val);
    return $isRilObj(v) && v.k === K_SUM && v.tag === Number(tagId);
  },

  handlerPushFn(rt: RilRuntime, opId: RilValue, clo: RilValue): RilValue {
    const arms = new Map<number, HandlerArm>();
    arms.set(Number(opId), { kind: ARM_FN, closure: clo as RilClosure });
    rt.handlerStack.push({ promptId: 0, arms });
    return $UNIT;
  },
  handlerPushFnFrame(rt: RilRuntime, entries: RilValue): RilValue {
    rt.handlerStack.push({ promptId: 0, arms: decodeArmEntries(entries) });
    return $UNIT;
  },
  handlerPop(rt: RilRuntime): RilValue {
    rt.handlerStack.pop();
    return $UNIT;
  },
  handlerEnterFn(rt: RilRuntime, opId: RilValue): RilValue {
    const found = findHandler(rt, opId as number | bigint);
    if (!found) {
      rt.raise(`unhandled fn effect op ${String(opId)}`);
      return $UNIT;
    }
    const detached = rt.handlerStack.splice(found.idx);
    rt.detachedHandlers.push(detached);
    return found.arm.closure;
  },
  handlerLeaveFn(rt: RilRuntime): RilValue {
    const saved = rt.detachedHandlers.pop();
    if (saved) rt.handlerStack.push(...saved);
    return $UNIT;
  },

  closure(_rt: RilRuntime, fn: RilGeneratorFn, arity: RilValue, env: RilValue): RilClosure {
    const clo = $mkClo(fn, env);
    clo.arity = Number(arity);
    return clo;
  },
  closureAddress(rt: RilRuntime, clo: RilValue, expectedArity: RilValue): RilGeneratorFn | null {
    const c = $unwrapDraft(clo);
    if (
      !$isRilObj(c) ||
      c.k !== K_CLO ||
      (c.arity !== undefined && c.arity !== Number(expectedArity))
    ) {
      rt.raise("invalid callable");
      return null;
    }
    return c.fn;
  },
  closureEnvironment(rt: RilRuntime, clo: RilValue): RilValue {
    const c = $unwrapDraft(clo);
    if (!$isRilObj(c) || c.k !== K_CLO) {
      rt.raise("invalid callable");
      return $UNIT;
    }
    return c.env;
  },

  finish(rt: RilRuntime, value: RilValue): number {
    if (rt.unwindState === UNWIND_PANIC) {
      const trace = rt.panicTrace ?? rt.formatStackTrace();
      const msg = trace
        ? `[RT_PANIC] ${rt.panicMessage}\n${trace}`
        : `[RT_PANIC] ${rt.panicMessage}`;
      if (rt.host.eprintRaw) rt.host.eprintRaw(`${msg}\n`);
      else CONSOLE_GLOBAL.console?.error(msg);
      return 1;
    }
    if (rt.unwindState === UNWIND_EXIT) {
      return rt.exitCode;
    }
    const v = $unwrapDraft(value);
    if ($isRilObj(v) && v.k === K_SUM && v.tag === TAG_ERR && v.f.length === 1) {
      const msg = $unwrapDraft(v.f[0]!);
      const text = $isRilObj(msg) && msg.k === K_STR ? msg.s : String(msg);
      if (rt.host.eprintRaw) rt.host.eprintRaw(`${text}\n`);
      else CONSOLE_GLOBAL.console?.error(text);
      return 1;
    }
    return 0;
  },
} as unknown as RilRuntimeOps;

export function registerOps(partial: Partial<RilRuntimeOps>): void {
  Object.assign($ops, partial);
}
