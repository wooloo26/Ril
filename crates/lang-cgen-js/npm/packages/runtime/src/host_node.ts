// @ril/runtime/node — Node.js / Electron Main / Bun / Deno OS host adapter

import { type ChildProcess, spawn, spawnSync } from "node:child_process";
import dgram from "node:dgram";
import dns from "node:dns/promises";
import fs from "node:fs";
import net from "node:net";
import os from "node:os";
import path from "node:path";
import {
  $err,
  $mkArr,
  $mkBytes,
  $mkMap,
  $mkStr,
  $mkTup,
  $NONE,
  $ok,
  $some,
  $UNIT,
  $unwrapDraft,
  type RilArray,
  type RilBytes,
  type RilMap,
  type RilStr,
  type RilSum,
  type RilValue,
} from "./values.ts";
import type { AwaitSignal, RilHostAdapter, RilRuntime } from "./vm.ts";

interface ChildState {
  readonly child: ChildProcess;
  readonly stdout: Buffer[];
  readonly stderr: Buffer[];
  done: boolean;
  status: number;
  signal: NodeJS.Signals | null;
  waitResolve: (() => void) | null;
}

// @ril-section: OS_HOST
function mapSignal(sig: NodeJS.Signals | null): RilSum {
  if (!sig) return $NONE;
  const code = (os.constants.signals as Record<string, number | undefined>)[sig];
  return code !== undefined ? $some(BigInt(code)) : $NONE;
}

// @ril-end-section

// @ril-section: STDIO | OS_HOST
function errMsg(e: unknown): string {
  return e instanceof Error ? e.message : String(e);
}

// @ril-end-section

// @ril-section: NET
function mapNetErr(e: unknown): bigint {
  const err = e as NodeJS.ErrnoException | null | undefined;
  switch (err?.code) {
    case "ECONNREFUSED":
      return 0n;
    case "ECONNRESET":
      return 1n;
    case "EPIPE":
      return 2n;
    case "EADDRINUSE":
      return 3n;
    case "EADDRNOTAVAIL":
      return 4n;
    case "ENOTFOUND":
    case "EAI_NONAME":
    case "ENOENT":
      return 5n;
    case "ETIMEDOUT":
      return 6n;
    case "EACCES":
    case "EPERM":
      return 7n;
    case "EINVAL":
      return 8n;
    case "ERR_INVALID_IP_ADDRESS":
    case "ERR_SOCKET_BAD_PORT":
      return 9n;
    case "EAGAIN":
    case "EWOULDBLOCK":
      return 11n;
    default: {
      const errno = typeof err?.errno === "number" ? err.errno : -1;
      return errno < 0 ? BigInt(errno) : BigInt(-(errno || 1));
    }
  }
}

interface TcpStreamState {
  readonly socket: net.Socket;
  readonly chunks: Uint8Array[];
  eof: boolean;
  closed: boolean;
  errCode: bigint | null;
  readWaiter: (() => void) | null;
}

interface TcpListenerState {
  readonly server: net.Server;
  readonly queue: net.Socket[];
  readonly waiters: ((res: RilValue) => void)[];
  closed: boolean;
}

interface UdpSocketState {
  readonly socket: dgram.Socket;
  readonly queue: { data: Uint8Array; host: string; port: number }[];
  readonly waiters: ((res: RilValue) => void)[];
  closed: boolean;
}

// @ril-end-section

export function createNodeHost(): RilHostAdapter {
  // @ril-section: TIME
  const startHr: bigint = process.hrtime.bigint();
  // @ril-end-section
  // @ril-section: OS_HOST
  const children: Map<bigint, ChildState> = new Map();
  let nextChildId = 1n;
  // @ril-end-section
  // @ril-section: CONC
  const SIG_NAMES: readonly NodeJS.Signals[] = [
    "SIGINT",
    "SIGTERM",
    "SIGHUP",
    "SIGUSR1",
    "SIGUSR2",
  ];
  let sigRefCount = 0;
  let nextSigToken = 1n;
  const sigPending: number[] = [0, 0, 0, 0, 0];
  const sigWaiters: (() => void)[][] = [[], [], [], [], []];
  const sigHandlers: (() => void)[] = [];
  // @ril-end-section
  // @ril-section: NET
  const tcpStreams: Map<bigint, TcpStreamState> = new Map();
  const tcpListeners: Map<bigint, TcpListenerState> = new Map();
  const udpSockets: Map<bigint, UdpSocketState> = new Map();
  let nextNetId = 1n;

  function attachTcpStream(socket: net.Socket): bigint {
    const id = nextNetId++;
    const st: TcpStreamState = {
      socket,
      chunks: [],
      eof: false,
      closed: false,
      errCode: null,
      readWaiter: null,
    };
    const wake = (): void => {
      const w = st.readWaiter;
      st.readWaiter = null;
      if (w) w();
    };
    socket.on("data", (buf: Buffer) => {
      st.chunks.push(new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength));
      wake();
    });
    socket.on("end", () => {
      st.eof = true;
      wake();
    });
    socket.on("close", () => {
      st.eof = true;
      wake();
    });
    socket.on("error", (err: Error) => {
      if (st.errCode === null) st.errCode = mapNetErr(err);
      wake();
    });
    tcpStreams.set(id, st);
    return id;
  }

  function consumeTcpBytes(st: TcpStreamState, maxBytes: number): Uint8Array {
    if (maxBytes <= 0 || st.chunks.length === 0) return new Uint8Array(0);
    const first = st.chunks[0]!;
    if (first.byteLength <= maxBytes) {
      st.chunks.shift();
      return first;
    }
    const head = first.slice(0, maxBytes);
    st.chunks[0] = first.subarray(maxBytes);
    return head;
  }

  // @ril-end-section

  return {
    printRaw(text: string): void {
      process.stdout.write(text);
    },
    eprintRaw(text: string): void {
      process.stderr.write(text);
    },
    // @ril-section: STDIO
    print(_rt: RilRuntime, v: RilValue): RilValue {
      process.stdout.write(($unwrapDraft(v) as RilStr).s);
      return $UNIT;
    },
    eprint(_rt: RilRuntime, v: RilValue): RilValue {
      process.stderr.write(($unwrapDraft(v) as RilStr).s);
      return $UNIT;
    },
    readStdinBytes(): RilValue {
      try {
        return $ok($mkBytes(fs.readFileSync(0)));
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    readStdinLine(): RilValue {
      try {
        const chunks: number[] = [];
        const buf = Buffer.alloc(1);
        while (true) {
          const n = fs.readSync(0, buf, 0, 1, null);
          if (n === 0) break;
          const byte = buf[0]!;
          chunks.push(byte);
          if (byte === 0x0a) break;
        }
        if (chunks.length === 0) return $ok($NONE);
        return $ok($some($mkStr(Buffer.from(chunks).toString("utf8"))));
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    readStdinExact(_rt: RilRuntime, count: RilValue): RilValue {
      const n = Number(count);
      if (n < 0) return $err($mkStr("negative byte count"));
      try {
        const buf = Buffer.alloc(n);
        let off = 0;
        while (off < n) {
          const r = fs.readSync(0, buf, off, n - off, null);
          if (r === 0) return $err($mkStr("unexpected EOF"));
          off += r;
        }
        return $ok($mkBytes(new Uint8Array(buf)));
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    // @ril-end-section
    // @ril-section: TIME
    timeNowMs(): bigint {
      return (process.hrtime.bigint() - startHr) / 1_000_000n;
    },
    timeNowNs(): bigint {
      return process.hrtime.bigint() - startHr;
    },
    timeSleepMs(_rt: RilRuntime, ms: RilValue): RilValue | AwaitSignal {
      const dur = Number(ms);
      if (dur <= 0) return $UNIT;
      let timer: ReturnType<typeof setTimeout> | null = null;
      const promise = new Promise<void>((resolve) => {
        timer = setTimeout(() => {
          timer = null;
          resolve();
        }, dur);
      });
      return {
        $rilAwait: true,
        promise,
        onResolve: (): RilValue => $UNIT,
        cancel: (): void => {
          if (timer !== null) {
            clearTimeout(timer);
            timer = null;
          }
        },
      };
    },
    // @ril-end-section
    // @ril-section: OS_HOST
    envArgs(): RilValue {
      return $mkArr(process.argv.slice(1).map($mkStr));
    },
    envVar(_rt: RilRuntime, name: RilValue): RilValue {
      const v = process.env[($unwrapDraft(name) as RilStr).s];
      return v === undefined ? $NONE : $some($mkStr(v));
    },
    envVars(): RilValue {
      const entries: [RilValue, RilValue][] = [];
      for (const [k, v] of Object.entries(process.env)) {
        if (v !== undefined) entries.push([$mkStr(k), $mkStr(v)]);
      }
      return $mkMap(entries);
    },
    envCurrentDir(): RilValue {
      try {
        return $ok($mkStr(process.cwd()));
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    fsReadBytes(_rt: RilRuntime, p: RilValue): RilValue {
      try {
        return $ok($mkBytes(new Uint8Array(fs.readFileSync(($unwrapDraft(p) as RilStr).s))));
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    fsWriteBytes(_rt: RilRuntime, p: RilValue, data: RilValue): RilValue {
      try {
        fs.writeFileSync(($unwrapDraft(p) as RilStr).s, ($unwrapDraft(data) as RilBytes).b);
        return $ok($UNIT);
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    fsReadDir(_rt: RilRuntime, p: RilValue): RilValue {
      try {
        const entries = fs
          .readdirSync(($unwrapDraft(p) as RilStr).s, { withFileTypes: true })
          .sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
        return $ok(
          $mkArr(
            entries.map((d) => {
              const kind = d.isFile() ? 0n : d.isDirectory() ? 1n : d.isSymbolicLink() ? 2n : 3n;
              return $mkTup([$mkStr(d.name), kind]);
            }),
          ),
        );
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    fsMetadata(_rt: RilRuntime, p: RilValue): RilValue {
      try {
        const st = fs.lstatSync(($unwrapDraft(p) as RilStr).s);
        const kind = st.isFile() ? 0n : st.isDirectory() ? 1n : st.isSymbolicLink() ? 2n : 3n;
        const readonly = (st.mode & 0o222) === 0;
        return $ok($mkTup([kind, BigInt(st.size), readonly, BigInt(Math.trunc(st.mtimeMs))]));
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    fsCanonicalize(_rt: RilRuntime, p: RilValue): RilValue {
      try {
        return $ok($mkStr(fs.realpathSync(($unwrapDraft(p) as RilStr).s)));
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    fsCreateDirAll(_rt: RilRuntime, p: RilValue): RilValue {
      try {
        fs.mkdirSync(($unwrapDraft(p) as RilStr).s, { recursive: true });
        return $ok($UNIT);
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    fsRemoveFile(_rt: RilRuntime, p: RilValue): RilValue {
      try {
        fs.unlinkSync(($unwrapDraft(p) as RilStr).s);
        return $ok($UNIT);
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    fsRemoveDirAll(_rt: RilRuntime, p: RilValue): RilValue {
      try {
        fs.rmSync(($unwrapDraft(p) as RilStr).s, { recursive: true, force: false });
        return $ok($UNIT);
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    fsRename(_rt: RilRuntime, from: RilValue, to: RilValue): RilValue {
      try {
        fs.renameSync(($unwrapDraft(from) as RilStr).s, ($unwrapDraft(to) as RilStr).s);
        return $ok($UNIT);
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    fsMakeTempDir(_rt: RilRuntime, prefix: RilValue): RilValue {
      try {
        const dir = fs.mkdtempSync(path.join(os.tmpdir(), ($unwrapDraft(prefix) as RilStr).s));
        return $ok($mkStr(dir));
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    fsReadLink(_rt: RilRuntime, p: RilValue): RilValue {
      try {
        return $ok($mkStr(fs.readlinkSync(($unwrapDraft(p) as RilStr).s)));
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    fsSymlink(_rt: RilRuntime, target: RilValue, link: RilValue): RilValue {
      try {
        fs.symlinkSync(($unwrapDraft(target) as RilStr).s, ($unwrapDraft(link) as RilStr).s);
        return $ok($UNIT);
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    fsSync(_rt: RilRuntime, p: RilValue): RilValue {
      const ps = ($unwrapDraft(p) as RilStr).s;
      let fd = -1;
      try {
        fd = fs.openSync(ps, "r");
        fs.fsyncSync(fd);
        return $ok($UNIT);
      } catch (e) {
        const code = (e as NodeJS.ErrnoException)?.code;
        if (code === "EISDIR" || code === "EINVAL" || code === "EPERM") {
          if (fs.existsSync(ps)) return $ok($UNIT);
        }
        return $err($mkStr(errMsg(e)));
      } finally {
        if (fd >= 0) {
          try {
            fs.closeSync(fd);
          } catch {}
        }
      }
    },
    fsSetMode(_rt: RilRuntime, p: RilValue, mode: RilValue): RilValue {
      try {
        fs.chmodSync(($unwrapDraft(p) as RilStr).s, Number(mode));
        return $ok($UNIT);
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    procRun(
      _rt: RilRuntime,
      program: RilValue,
      args: RilValue,
      cwd: RilValue,
      envMap: RilValue,
      clearEnv: RilValue,
      stdin: RilValue,
      timeoutMs: RilValue,
    ): RilValue {
      try {
        const env: NodeJS.ProcessEnv = clearEnv ? {} : { ...process.env };
        for (const [k, v] of ($unwrapDraft(envMap) as RilMap).e) {
          env[($unwrapDraft(k) as RilStr).s] = ($unwrapDraft(v) as RilStr).s;
        }
        const cwdSum = $unwrapDraft(cwd) as RilSum;
        const timeoutSum = $unwrapDraft(timeoutMs) as RilSum;
        const opts: Parameters<typeof spawnSync>[2] = {
          env,
          input: Buffer.from(($unwrapDraft(stdin) as RilBytes).b),
        };
        if (cwdSum.tag === 1) opts.cwd = ($unwrapDraft(cwdSum.f[0]!) as RilStr).s;
        if (timeoutSum.tag === 1) opts.timeout = Number(timeoutSum.f[0]);

        const r = spawnSync(
          ($unwrapDraft(program) as RilStr).s,
          ($unwrapDraft(args) as RilArray).e.map((x) => ($unwrapDraft(x) as RilStr).s),
          opts,
        );
        const errCode = (r.error as NodeJS.ErrnoException | undefined)?.code;
        if (r.error && errCode !== "ETIMEDOUT") return $err($mkStr(r.error.message));
        const timedOut = errCode === "ETIMEDOUT";
        const stdoutBuf = Buffer.isBuffer(r.stdout) ? new Uint8Array(r.stdout) : new Uint8Array();
        const stderrBuf = Buffer.isBuffer(r.stderr) ? new Uint8Array(r.stderr) : new Uint8Array();
        return $ok(
          $mkTup([
            BigInt(r.status ?? -1),
            mapSignal(r.signal),
            timedOut,
            $mkBytes(stdoutBuf),
            $mkBytes(stderrBuf),
          ]),
        );
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    procExit(rt: RilRuntime, code: RilValue): RilValue {
      rt.setExit(Number(code));
      return $UNIT;
    },
    procSpawn(
      _rt: RilRuntime,
      program: RilValue,
      args: RilValue,
      cwd: RilValue,
      envMap: RilValue,
      clearEnv: RilValue,
      stdin: RilValue,
    ): RilValue {
      try {
        const env: NodeJS.ProcessEnv = clearEnv ? {} : { ...process.env };
        for (const [k, v] of ($unwrapDraft(envMap) as RilMap).e) {
          env[($unwrapDraft(k) as RilStr).s] = ($unwrapDraft(v) as RilStr).s;
        }
        const cwdSum = $unwrapDraft(cwd) as RilSum;
        const spawnOpts: Parameters<typeof spawn>[2] = { env };
        if (cwdSum.tag === 1) spawnOpts.cwd = ($unwrapDraft(cwdSum.f[0]!) as RilStr).s;
        const child = spawn(
          ($unwrapDraft(program) as RilStr).s,
          ($unwrapDraft(args) as RilArray).e.map((x) => ($unwrapDraft(x) as RilStr).s),
          spawnOpts,
        );
        const state: ChildState = {
          child,
          stdout: [],
          stderr: [],
          done: false,
          status: -1,
          signal: null,
          waitResolve: null,
        };
        child.stdout?.on("data", (d: Buffer) => state.stdout.push(d));
        child.stderr?.on("data", (d: Buffer) => state.stderr.push(d));
        child.on("close", (code, sig) => {
          state.done = true;
          state.status = code ?? -1;
          state.signal = sig;
          if (state.waitResolve) state.waitResolve();
        });
        const stdinBytes = ($unwrapDraft(stdin) as RilBytes).b;
        if (stdinBytes.length > 0) child.stdin?.write(Buffer.from(stdinBytes));
        child.stdin?.end();
        const id = nextChildId++;
        children.set(id, state);
        return $ok(id);
      } catch (e) {
        return $err($mkStr(errMsg(e)));
      }
    },
    procWait(_rt: RilRuntime, handle: RilValue, timeoutMs: RilValue): RilValue | AwaitSignal {
      const hid = handle as bigint;
      const state = children.get(hid);
      if (!state) return $err($mkStr("invalid child process handle"));
      const pack = (timedOut: boolean): RilValue =>
        $ok(
          $mkTup([
            BigInt(state.status),
            mapSignal(state.signal),
            timedOut,
            $mkBytes(new Uint8Array(Buffer.concat(state.stdout))),
            $mkBytes(new Uint8Array(Buffer.concat(state.stderr))),
          ]),
        );
      if (state.done) {
        children.delete(hid);
        return pack(false);
      }
      const timeoutSum = $unwrapDraft(timeoutMs) as RilSum;
      let timer: ReturnType<typeof setTimeout> | null = null;
      return {
        $rilAwait: true,
        promise: new Promise<boolean>((resolve) => {
          if (timeoutSum.tag === 1) {
            timer = setTimeout(() => {
              timer = null;
              state.child.kill("SIGKILL");
              resolve(true);
            }, Number(timeoutSum.f[0]));
          }
          state.waitResolve = () => {
            if (timer) {
              clearTimeout(timer);
              timer = null;
            }
            resolve(false);
          };
        }),
        onResolve: (timedOut: unknown): RilValue => {
          children.delete(hid);
          return pack(Boolean(timedOut));
        },
        cancel: (): void => {
          if (timer) {
            clearTimeout(timer);
            timer = null;
          }
          state.waitResolve = null;
        },
      };
    },
    procTryWait(_rt: RilRuntime, handle: RilValue): RilValue {
      const hid = handle as bigint;
      const state = children.get(hid);
      if (!state) return $err($mkStr("invalid child process handle"));
      if (!state.done) return $ok($NONE);
      children.delete(hid);
      return $ok(
        $some(
          $mkTup([
            BigInt(state.status),
            mapSignal(state.signal),
            false,
            $mkBytes(new Uint8Array(Buffer.concat(state.stdout))),
            $mkBytes(new Uint8Array(Buffer.concat(state.stderr))),
          ]),
        ),
      );
    },
    procKill(_rt: RilRuntime, handle: RilValue): RilValue {
      const hid = handle as bigint;
      const state = children.get(hid);
      if (!state) return $err($mkStr("invalid child process handle"));
      state.child.kill("SIGKILL");
      children.delete(hid);
      return $ok($UNIT);
    },
    procExec(): RilValue {
      return $err($mkStr("Process::exec is not supported on Node.js target"));
    },
    // @ril-end-section
    // @ril-section: CONC
    procSignalEnter(): bigint {
      if (sigRefCount === 0) {
        for (let i = 0; i < SIG_NAMES.length; i++) {
          sigPending[i] = 0;
          const idx = i;
          const fn = (): void => {
            const waiter = sigWaiters[idx]!.shift();
            if (waiter) {
              waiter();
            } else {
              sigPending[idx] = (sigPending[idx] ?? 0) + 1;
            }
          };
          sigHandlers[i] = fn;
          try {
            process.on(SIG_NAMES[i]!, fn);
          } catch {
            // Some POSIX signals (e.g. SIGUSR1 on Windows) may be unavailable.
          }
        }
      }
      sigRefCount++;
      return nextSigToken++;
    },
    procSignalWait(_rt: RilRuntime, code: RilValue): RilValue | AwaitSignal {
      const idx = Number(code);
      if (idx < 0 || idx >= SIG_NAMES.length) return $UNIT;
      if ((sigPending[idx] ?? 0) > 0) {
        sigPending[idx] = sigPending[idx]! - 1;
        return $UNIT;
      }
      let waiterFn: (() => void) | null = null;
      const promise = new Promise<void>((resolve) => {
        waiterFn = resolve;
        sigWaiters[idx]!.push(resolve);
      });
      return {
        $rilAwait: true,
        promise,
        onResolve: (): RilValue => $UNIT,
        cancel: (): void => {
          if (waiterFn) {
            const pos = sigWaiters[idx]!.indexOf(waiterFn);
            if (pos >= 0) sigWaiters[idx]!.splice(pos, 1);
            waiterFn = null;
          }
        },
      };
    },
    procSignalExit(): RilValue {
      if (sigRefCount <= 0) return $UNIT;
      sigRefCount--;
      if (sigRefCount === 0) {
        for (let i = 0; i < SIG_NAMES.length; i++) {
          const fn = sigHandlers[i];
          if (fn) {
            try {
              process.removeListener(SIG_NAMES[i]!, fn);
            } catch {
              // Ignore listener removal errors on unsupported signals.
            }
          }
          sigPending[i] = 0;
        }
        sigHandlers.length = 0;
      }
      return $UNIT;
    },
    // @ril-end-section
    // @ril-section: NET
    netDnsResolve(_rt: RilRuntime, host: RilValue): RilValue | AwaitSignal {
      const hostname = ($unwrapDraft(host) as RilStr).s;
      return {
        $rilAwait: true,
        promise: dns
          .lookup(hostname, { all: true })
          .then((entries): RilValue => {
            const seen: string[] = [];
            for (const entry of entries) {
              if (!seen.includes(entry.address)) seen.push(entry.address);
            }
            return $ok($mkArr(seen.map($mkStr)));
          })
          .catch((e): RilValue => $err(mapNetErr(e))),
      };
    },
    netTcpConnect(_rt: RilRuntime, host: RilValue, port: RilValue): RilValue | AwaitSignal {
      const h = ($unwrapDraft(host) as RilStr).s;
      const p = Number(port);
      let socket: net.Socket | null = null;
      const promise = new Promise<RilValue>((resolve) => {
        try {
          socket = net.createConnection({ host: h, port: p });
        } catch (e) {
          resolve($err(mapNetErr(e)));
          return;
        }
        const s = socket;
        let settled = false;
        const onConnect = (): void => {
          if (settled) return;
          settled = true;
          s.removeListener("error", onError);
          const id = attachTcpStream(s);
          resolve($ok(id));
        };
        const onError = (err: Error): void => {
          if (settled) return;
          settled = true;
          s.removeListener("connect", onConnect);
          s.destroy();
          resolve($err(mapNetErr(err)));
        };
        s.once("connect", onConnect);
        s.once("error", onError);
      });
      return {
        $rilAwait: true,
        promise,
        cancel: (): void => {
          if (socket) socket.destroy();
        },
      };
    },
    netTcpListen(_rt: RilRuntime, host: RilValue, port: RilValue): RilValue | AwaitSignal {
      const h = ($unwrapDraft(host) as RilStr).s;
      const p = Number(port);
      const server = net.createServer();
      const st: TcpListenerState = {
        server,
        queue: [],
        waiters: [],
        closed: false,
      };
      server.on("connection", (sock: net.Socket) => {
        if (st.closed) {
          sock.destroy();
          return;
        }
        const waiter = st.waiters.shift();
        if (waiter) {
          const sid = attachTcpStream(sock);
          const peerHost = sock.remoteAddress ?? "127.0.0.1";
          const peerPort = sock.remotePort ?? 0;
          waiter($ok($mkTup([sid, $mkStr(peerHost), BigInt(peerPort)])));
        } else {
          st.queue.push(sock);
        }
      });
      const promise = new Promise<RilValue>((resolve) => {
        let settled = false;
        const onListen = (): void => {
          if (settled) return;
          settled = true;
          server.removeListener("error", onError);
          const lid = nextNetId++;
          tcpListeners.set(lid, st);
          resolve($ok(lid));
        };
        const onError = (err: Error): void => {
          if (settled) return;
          settled = true;
          server.removeListener("listening", onListen);
          server.close();
          resolve($err(mapNetErr(err)));
        };
        server.once("listening", onListen);
        server.once("error", onError);
        try {
          server.listen(p, h);
        } catch (e) {
          onError(e as Error);
        }
      });
      return {
        $rilAwait: true,
        promise,
        cancel: (): void => {
          st.closed = true;
          server.close();
        },
      };
    },
    netTcpListenOpts(
      rt: RilRuntime,
      host: RilValue,
      port: RilValue,
      _reuseAddr: RilValue,
    ): RilValue | AwaitSignal {
      return this.netTcpListen!(rt, host, port);
    },
    netTcpSetOptions(
      _rt: RilRuntime,
      streamId: RilValue,
      nodelay: RilValue,
      _sendBuf: RilValue,
      _recvBuf: RilValue,
    ): RilValue {
      const st = tcpStreams.get(streamId as bigint);
      if (!st || st.closed) return $err(10n);
      try {
        st.socket.setNoDelay(Boolean(nodelay));
        return $ok($UNIT);
      } catch (e) {
        return $err(mapNetErr(e));
      }
    },
    netTcpAccept(_rt: RilRuntime, listenerId: RilValue): RilValue | AwaitSignal {
      const st = tcpListeners.get(listenerId as bigint);
      if (!st || st.closed) return $err(10n);
      const queued = st.queue.shift();
      if (queued) {
        const sid = attachTcpStream(queued);
        const peerHost = queued.remoteAddress ?? "127.0.0.1";
        const peerPort = queued.remotePort ?? 0;
        return $ok($mkTup([sid, $mkStr(peerHost), BigInt(peerPort)]));
      }
      let waiterFn: ((res: RilValue) => void) | null = null;
      const promise = new Promise<RilValue>((resolve) => {
        waiterFn = resolve;
        st.waiters.push(resolve);
      });
      return {
        $rilAwait: true,
        promise,
        cancel: (): void => {
          if (waiterFn) {
            const idx = st.waiters.indexOf(waiterFn);
            if (idx >= 0) st.waiters.splice(idx, 1);
            waiterFn = null;
          }
        },
      };
    },
    netTcpRead(_rt: RilRuntime, streamId: RilValue, maxBytes: RilValue): RilValue | AwaitSignal {
      const st = tcpStreams.get(streamId as bigint);
      if (!st || st.closed) return $err(10n);
      const limit = Math.max(0, Number(maxBytes));
      if (limit === 0) return $ok($mkBytes(new Uint8Array(0)));
      if (st.chunks.length > 0) {
        return $ok($mkBytes(consumeTcpBytes(st, limit)));
      }
      if (st.errCode !== null) {
        const code = st.errCode;
        st.errCode = null;
        return $err(code);
      }
      if (st.eof) return $ok($mkBytes(new Uint8Array(0)));
      const promise = new Promise<RilValue>((resolve) => {
        st.readWaiter = () => {
          if (st.closed) {
            resolve($err(10n));
          } else if (st.chunks.length > 0) {
            resolve($ok($mkBytes(consumeTcpBytes(st, limit))));
          } else if (st.errCode !== null) {
            const code = st.errCode;
            st.errCode = null;
            resolve($err(code));
          } else {
            resolve($ok($mkBytes(new Uint8Array(0))));
          }
        };
      });
      return {
        $rilAwait: true,
        promise,
        cancel: (): void => {
          st.readWaiter = null;
        },
      };
    },
    netTcpWrite(_rt: RilRuntime, streamId: RilValue, data: RilValue): RilValue | AwaitSignal {
      const st = tcpStreams.get(streamId as bigint);
      if (!st || st.closed) return $err(10n);
      const bytes = ($unwrapDraft(data) as RilBytes).b;
      const promise = new Promise<RilValue>((resolve) => {
        try {
          st.socket.write(Buffer.from(bytes), (err) => {
            if (err) resolve($err(mapNetErr(err)));
            else resolve($ok(BigInt(bytes.byteLength)));
          });
        } catch (e) {
          resolve($err(mapNetErr(e)));
        }
      });
      return { $rilAwait: true, promise };
    },
    netTcpClose(_rt: RilRuntime, streamId: RilValue): RilValue {
      const id = streamId as bigint;
      const st = tcpStreams.get(id);
      if (st) {
        st.closed = true;
        tcpStreams.delete(id);
        const w = st.readWaiter;
        st.readWaiter = null;
        st.socket.destroy();
        if (w) w();
      }
      return $UNIT;
    },
    netTcpListenerClose(_rt: RilRuntime, listenerId: RilValue): RilValue {
      const id = listenerId as bigint;
      const st = tcpListeners.get(id);
      if (st) {
        st.closed = true;
        tcpListeners.delete(id);
        for (const s of st.queue.splice(0)) s.destroy();
        for (const w of st.waiters.splice(0)) w($err(10n));
        st.server.close();
      }
      return $UNIT;
    },
    netTcpLocalAddr(_rt: RilRuntime, listenerId: RilValue): RilValue {
      const st = tcpListeners.get(listenerId as bigint);
      if (!st || st.closed) return $err(10n);
      const addr = st.server.address();
      if (!addr || typeof addr === "string") return $err(9n);
      return $ok($mkTup([$mkStr(addr.address), BigInt(addr.port)]));
    },
    netUdpBind(_rt: RilRuntime, host: RilValue, port: RilValue): RilValue | AwaitSignal {
      const h = ($unwrapDraft(host) as RilStr).s;
      const p = Number(port);
      const sock = dgram.createSocket(h.includes(":") ? "udp6" : "udp4");
      const st: UdpSocketState = {
        socket: sock,
        queue: [],
        waiters: [],
        closed: false,
      };
      sock.on("message", (msg: Buffer, rinfo: dgram.RemoteInfo) => {
        if (st.closed) return;
        const payload = new Uint8Array(msg.buffer, msg.byteOffset, msg.byteLength);
        const waiter = st.waiters.shift();
        if (waiter) {
          waiter($ok($mkTup([$mkBytes(payload), $mkStr(rinfo.address), BigInt(rinfo.port)])));
        } else {
          st.queue.push({ data: payload, host: rinfo.address, port: rinfo.port });
        }
      });
      const promise = new Promise<RilValue>((resolve) => {
        let settled = false;
        const onListen = (): void => {
          if (settled) return;
          settled = true;
          sock.removeListener("error", onError);
          const sid = nextNetId++;
          udpSockets.set(sid, st);
          resolve($ok(sid));
        };
        const onError = (err: Error): void => {
          if (settled) return;
          settled = true;
          sock.removeListener("listening", onListen);
          try {
            sock.close();
          } catch {
            // ignore
          }
          resolve($err(mapNetErr(err)));
        };
        sock.once("listening", onListen);
        sock.once("error", onError);
        try {
          sock.bind(p, h);
        } catch (e) {
          onError(e as Error);
        }
      });
      return {
        $rilAwait: true,
        promise,
        cancel: (): void => {
          st.closed = true;
          try {
            sock.close();
          } catch {
            // ignore
          }
        },
      };
    },
    netUdpSendTo(
      _rt: RilRuntime,
      sockId: RilValue,
      data: RilValue,
      host: RilValue,
      port: RilValue,
    ): RilValue | AwaitSignal {
      const st = udpSockets.get(sockId as bigint);
      if (!st || st.closed) return $err(10n);
      const bytes = ($unwrapDraft(data) as RilBytes).b;
      const h = ($unwrapDraft(host) as RilStr).s;
      const p = Number(port);
      const promise = new Promise<RilValue>((resolve) => {
        try {
          st.socket.send(Buffer.from(bytes), p, h, (err, sent) => {
            if (err) resolve($err(mapNetErr(err)));
            else resolve($ok(BigInt(sent)));
          });
        } catch (e) {
          resolve($err(mapNetErr(e)));
        }
      });
      return { $rilAwait: true, promise };
    },
    netUdpRecvFrom(_rt: RilRuntime, sockId: RilValue, maxBytes: RilValue): RilValue | AwaitSignal {
      const st = udpSockets.get(sockId as bigint);
      if (!st || st.closed) return $err(10n);
      const limit = Math.max(0, Number(maxBytes));
      const queued = st.queue.shift();
      if (queued) {
        const sliced = queued.data.byteLength > limit ? queued.data.slice(0, limit) : queued.data;
        return $ok($mkTup([$mkBytes(sliced), $mkStr(queued.host), BigInt(queued.port)]));
      }
      let waiterFn: ((res: RilValue) => void) | null = null;
      const promise = new Promise<RilValue>((resolve) => {
        waiterFn = (raw: RilValue) => {
          const sum = raw as RilSum;
          if (sum.tag === 0 && sum.f.length === 1) {
            const tup = sum.f[0] as { f: RilValue[] };
            const rb = tup.f[0] as RilBytes;
            if (rb.b.byteLength > limit) {
              resolve($ok($mkTup([$mkBytes(rb.b.slice(0, limit)), tup.f[1]!, tup.f[2]!])));
              return;
            }
          }
          resolve(raw);
        };
        st.waiters.push(waiterFn);
      });
      return {
        $rilAwait: true,
        promise,
        cancel: (): void => {
          if (waiterFn) {
            const idx = st.waiters.indexOf(waiterFn);
            if (idx >= 0) st.waiters.splice(idx, 1);
            waiterFn = null;
          }
        },
      };
    },
    netUdpClose(_rt: RilRuntime, sockId: RilValue): RilValue {
      const id = sockId as bigint;
      const st = udpSockets.get(id);
      if (st) {
        st.closed = true;
        udpSockets.delete(id);
        for (const w of st.waiters.splice(0)) w($err(10n));
        try {
          st.socket.close();
        } catch {
          // ignore
        }
      }
      return $UNIT;
    },
    netUdpLocalAddr(_rt: RilRuntime, sockId: RilValue): RilValue {
      const st = udpSockets.get(sockId as bigint);
      if (!st || st.closed) return $err(10n);
      try {
        const addr = st.socket.address();
        return $ok($mkTup([$mkStr(addr.address), BigInt(addr.port)]));
      } catch (e) {
        return $err(mapNetErr(e));
      }
    },
    netUnixConnect(_rt: RilRuntime, p: RilValue): RilValue | AwaitSignal {
      const sockPath = ($unwrapDraft(p) as RilStr).s;
      let socket: net.Socket | null = null;
      const promise = new Promise<RilValue>((resolve) => {
        let settled = false;
        const s = net.createConnection({ path: sockPath });
        socket = s;
        const onConnect = (): void => {
          if (settled) return;
          settled = true;
          s.removeListener("error", onError);
          resolve($ok(attachTcpStream(s)));
        };
        const onError = (err: Error): void => {
          if (settled) return;
          settled = true;
          s.removeListener("connect", onConnect);
          s.destroy();
          resolve($err(mapNetErr(err)));
        };
        s.once("connect", onConnect);
        s.once("error", onError);
      });
      return {
        $rilAwait: true,
        promise,
        cancel: (): void => {
          if (socket) socket.destroy();
        },
      };
    },
    netUnixListen(_rt: RilRuntime, p: RilValue): RilValue | AwaitSignal {
      const sockPath = ($unwrapDraft(p) as RilStr).s;
      const server = net.createServer();
      const st: TcpListenerState = {
        server,
        queue: [],
        waiters: [],
        closed: false,
      };
      server.on("connection", (sock: net.Socket) => {
        if (st.closed) {
          sock.destroy();
          return;
        }
        const waiter = st.waiters.shift();
        if (waiter) {
          waiter($ok(attachTcpStream(sock)));
        } else {
          st.queue.push(sock);
        }
      });
      const promise = new Promise<RilValue>((resolve) => {
        let settled = false;
        const onListen = (): void => {
          if (settled) return;
          settled = true;
          server.removeListener("error", onError);
          const lid = nextNetId++;
          tcpListeners.set(lid, st);
          resolve($ok(lid));
        };
        const onError = (err: Error): void => {
          if (settled) return;
          settled = true;
          server.removeListener("listening", onListen);
          server.close();
          resolve($err(mapNetErr(err)));
        };
        server.once("listening", onListen);
        server.once("error", onError);
        try {
          server.listen(sockPath);
        } catch (e) {
          onError(e as Error);
        }
      });
      return {
        $rilAwait: true,
        promise,
        cancel: (): void => {
          st.closed = true;
          server.close();
        },
      };
    },
    netUnixAccept(_rt: RilRuntime, listenerId: RilValue): RilValue | AwaitSignal {
      const st = tcpListeners.get(listenerId as bigint);
      if (!st || st.closed) return $err(10n);
      const queued = st.queue.shift();
      if (queued) {
        return $ok(attachTcpStream(queued));
      }
      let waiterFn: ((res: RilValue) => void) | null = null;
      const promise = new Promise<RilValue>((resolve) => {
        waiterFn = resolve;
        st.waiters.push(resolve);
      });
      return {
        $rilAwait: true,
        promise,
        cancel: (): void => {
          if (waiterFn) {
            const idx = st.waiters.indexOf(waiterFn);
            if (idx >= 0) st.waiters.splice(idx, 1);
            waiterFn = null;
          }
        },
      };
    },
    netUnixRead(rt: RilRuntime, streamId: RilValue, maxBytes: RilValue): RilValue | AwaitSignal {
      return this.netTcpRead!(rt, streamId, maxBytes);
    },
    netUnixWrite(rt: RilRuntime, streamId: RilValue, data: RilValue): RilValue | AwaitSignal {
      return this.netTcpWrite!(rt, streamId, data);
    },
    netUnixClose(rt: RilRuntime, streamId: RilValue): RilValue {
      return this.netTcpClose!(rt, streamId);
    },
    netUnixListenerClose(rt: RilRuntime, listenerId: RilValue): RilValue {
      return this.netTcpListenerClose!(rt, listenerId);
    },
    // @ril-end-section
    testIndex(): bigint {
      const raw = process.env["__TEST_INDEX"];
      return raw ? BigInt(Number.parseInt(raw, 10) || 0) : 0n;
    },
  };
}
