// @ril/runtime/host_node_os — Node.js OS host (env, fs, subprocess) and POSIX signal adapter.

import { type ChildProcess, spawn, spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { errMsg, registerNodeHostExtender } from "./host_node_core.ts";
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
import type { AwaitSignal, RilHostAdapter, RilRuntime } from "./vm_core.ts";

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
function terminateChild(state: ChildState): void {
  if (!state.done) state.child.kill("SIGKILL");
  // A descendant may have inherited the child's pipes. Once the handle is
  // consumed those streams must not keep the event loop alive.
  state.child.stdin?.destroy();
  state.child.stdout?.destroy();
  state.child.stderr?.destroy();
}

function mapSignal(sig: NodeJS.Signals | null): RilSum {
  if (!sig) return $NONE;
  const code = (os.constants.signals as Record<string, number | undefined>)[sig];
  return code !== undefined ? $some(BigInt(code)) : $NONE;
}

function envErr(e: unknown): RilValue {
  const code = (e as NodeJS.ErrnoException | undefined)?.code;
  let tag = 99n;
  if (code === "ENOENT") tag = 0n;
  else if (code === "EACCES" || code === "EPERM") tag = 1n;
  else if (code === "ENOSYS" || code === "EOPNOTSUPP") tag = 2n;
  return $err($mkTup([tag, $mkStr(errMsg(e))]));
}

function fsErr(e: unknown): RilValue {
  const code = (e as NodeJS.ErrnoException | undefined)?.code;
  let tag = 99n;
  if (code === "ENOENT") tag = 0n;
  else if (code === "EACCES" || code === "EPERM") tag = 1n;
  else if (code === "EEXIST") tag = 2n;
  else if (code === "ENOTDIR") tag = 3n;
  else if (code === "EISDIR") tag = 4n;
  else if (code === "ENOTEMPTY") tag = 5n;
  else if (code === "EINVAL" || code === "ENAMETOOLONG") tag = 6n;
  else if (code === "ELOOP") tag = 7n;
  else if (code === "ENOSYS" || code === "EOPNOTSUPP") tag = 8n;
  return $err($mkTup([tag, $mkStr(errMsg(e))]));
}

function procErr(e: unknown): RilValue {
  const code = (e as NodeJS.ErrnoException | undefined)?.code;
  let tag = 99n;
  if (code === "ENOENT") tag = 0n;
  else if (code === "EACCES" || code === "EPERM") tag = 1n;
  else if (code === "EINVAL") tag = 2n;
  else if (code === "ETIMEDOUT") tag = 4n;
  else if (code === "ENOSYS" || code === "EOPNOTSUPP") tag = 5n;
  return $err($mkTup([tag, $mkStr(errMsg(e))]));
}

// @ril-end-section

registerNodeHostExtender((adapter: RilHostAdapter): void => {
  // @ril-section: OS_HOST
  const children: Map<bigint, ChildState> = new Map();
  let nextChildId = 1n;
  const openFiles: Map<bigint, { readonly fd: number; pos: number; readonly append: boolean }> =
    new Map();
  let nextFileId = 1n;
  const encodeStat = (st: fs.Stats): RilValue => {
    const kind = st.isFile() ? 0n : st.isDirectory() ? 1n : st.isSymbolicLink() ? 2n : 3n;
    const readonly = (st.mode & 0o222) === 0;
    return $ok($mkTup([kind, BigInt(st.size), readonly, BigInt(Math.trunc(st.mtimeMs))]));
  };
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

  Object.assign(adapter, {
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
        return envErr(e);
      }
    },
    envTempDir(): RilValue {
      return $mkStr(os.tmpdir());
    },
    envHomeDir(): RilValue {
      try {
        const home = os.homedir();
        return home.length > 0 ? $some($mkStr(home)) : $NONE;
      } catch {
        return $NONE;
      }
    },
    envExecutablePath(): RilValue {
      if (process.execPath && process.execPath.length > 0) {
        return $ok($mkStr(process.execPath));
      }
      return $err($mkTup([2n, $mkStr("executable path unavailable")]));
    },
    fsReadBytes(_rt: RilRuntime, p: RilValue): RilValue {
      try {
        return $ok($mkBytes(new Uint8Array(fs.readFileSync(($unwrapDraft(p) as RilStr).s))));
      } catch (e) {
        return fsErr(e);
      }
    },
    fsWriteBytes(_rt: RilRuntime, p: RilValue, data: RilValue): RilValue {
      try {
        fs.writeFileSync(($unwrapDraft(p) as RilStr).s, ($unwrapDraft(data) as RilBytes).b);
        return $ok($UNIT);
      } catch (e) {
        return fsErr(e);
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
        return fsErr(e);
      }
    },
    fsMetadata(_rt: RilRuntime, p: RilValue): RilValue {
      try {
        const st = fs.statSync(($unwrapDraft(p) as RilStr).s);
        const kind = st.isFile() ? 0n : st.isDirectory() ? 1n : st.isSymbolicLink() ? 2n : 3n;
        const readonly = (st.mode & 0o222) === 0;
        return $ok($mkTup([kind, BigInt(st.size), readonly, BigInt(Math.trunc(st.mtimeMs))]));
      } catch (e) {
        return fsErr(e);
      }
    },
    fsCanonicalize(_rt: RilRuntime, p: RilValue): RilValue {
      try {
        return $ok($mkStr(fs.realpathSync(($unwrapDraft(p) as RilStr).s)));
      } catch (e) {
        return fsErr(e);
      }
    },
    fsCreateDirAll(_rt: RilRuntime, p: RilValue): RilValue {
      try {
        fs.mkdirSync(($unwrapDraft(p) as RilStr).s, { recursive: true });
        return $ok($UNIT);
      } catch (e) {
        return fsErr(e);
      }
    },
    fsRemoveFile(_rt: RilRuntime, p: RilValue): RilValue {
      try {
        fs.unlinkSync(($unwrapDraft(p) as RilStr).s);
        return $ok($UNIT);
      } catch (e) {
        return fsErr(e);
      }
    },
    fsRemoveDirAll(_rt: RilRuntime, p: RilValue): RilValue {
      try {
        fs.rmSync(($unwrapDraft(p) as RilStr).s, { recursive: true, force: false });
        return $ok($UNIT);
      } catch (e) {
        return fsErr(e);
      }
    },
    fsRename(_rt: RilRuntime, from: RilValue, to: RilValue): RilValue {
      try {
        fs.renameSync(($unwrapDraft(from) as RilStr).s, ($unwrapDraft(to) as RilStr).s);
        return $ok($UNIT);
      } catch (e) {
        return fsErr(e);
      }
    },
    fsMakeTempDir(_rt: RilRuntime, prefix: RilValue): RilValue {
      try {
        const dir = fs.mkdtempSync(path.join(os.tmpdir(), ($unwrapDraft(prefix) as RilStr).s));
        return $ok($mkStr(dir));
      } catch (e) {
        return fsErr(e);
      }
    },
    fsReadLink(_rt: RilRuntime, p: RilValue): RilValue {
      try {
        return $ok($mkStr(fs.readlinkSync(($unwrapDraft(p) as RilStr).s)));
      } catch (e) {
        return fsErr(e);
      }
    },
    fsSymlink(_rt: RilRuntime, target: RilValue, link: RilValue): RilValue {
      try {
        fs.symlinkSync(($unwrapDraft(target) as RilStr).s, ($unwrapDraft(link) as RilStr).s);
        return $ok($UNIT);
      } catch (e) {
        return fsErr(e);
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
        return fsErr(e);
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
        return fsErr(e);
      }
    },
    fsSymlinkMetadata(_rt: RilRuntime, p: RilValue): RilValue {
      try {
        return encodeStat(fs.lstatSync(($unwrapDraft(p) as RilStr).s));
      } catch (e) {
        return fsErr(e);
      }
    },
    fsFileOpen(_rt: RilRuntime, p: RilValue, flagsVal: RilValue): RilValue {
      try {
        const flags = Number(flagsVal);
        const read = (flags & 1) !== 0;
        const write = (flags & 2) !== 0;
        const create = (flags & 4) !== 0;
        const createNew = (flags & 8) !== 0;
        const truncate = (flags & 16) !== 0;
        const append = (flags & 32) !== 0;
        const c = fs.constants;
        let osFlags = read && write ? c.O_RDWR : write ? c.O_WRONLY : c.O_RDONLY;
        if (create || createNew) osFlags |= c.O_CREAT;
        if (createNew) osFlags |= c.O_EXCL;
        if (truncate) osFlags |= c.O_TRUNC;
        if (append) osFlags |= c.O_APPEND;
        const fd = fs.openSync(($unwrapDraft(p) as RilStr).s, osFlags, 0o666);
        const id = nextFileId++;
        const startPos = append ? fs.fstatSync(fd).size : 0;
        openFiles.set(id, { fd, pos: startPos, append });
        return $ok(id);
      } catch (e) {
        return fsErr(e);
      }
    },
    fsFileReadChunk(_rt: RilRuntime, handle: RilValue, maxBytes: RilValue): RilValue {
      const entry = openFiles.get(handle as bigint);
      if (!entry) return $err($mkTup([6n, $mkStr("file handle is closed or invalid")]));
      try {
        const cap = Math.min(Math.max(0, Number(maxBytes)), 4 * 1024 * 1024);
        if (cap === 0) return $ok($mkBytes(new Uint8Array(0)));
        const buf = Buffer.allocUnsafe(cap);
        const n = fs.readSync(entry.fd, buf, 0, cap, entry.pos);
        entry.pos += n;
        return $ok($mkBytes(new Uint8Array(buf.buffer, buf.byteOffset, n).slice()));
      } catch (e) {
        return fsErr(e);
      }
    },
    fsFileReadAt(
      _rt: RilRuntime,
      handle: RilValue,
      fileOffset: RilValue,
      maxBytes: RilValue,
    ): RilValue {
      const entry = openFiles.get(handle as bigint);
      if (!entry) return $err($mkTup([6n, $mkStr("file handle is closed or invalid")]));
      try {
        const off = Number(fileOffset);
        if (off < 0) return $err($mkTup([6n, $mkStr("negative file offset")]));
        const cap = Math.min(Math.max(0, Number(maxBytes)), 4 * 1024 * 1024);
        if (cap === 0) return $ok($mkBytes(new Uint8Array(0)));
        const buf = Buffer.allocUnsafe(cap);
        const n = fs.readSync(entry.fd, buf, 0, cap, off);
        return $ok($mkBytes(new Uint8Array(buf.buffer, buf.byteOffset, n).slice()));
      } catch (e) {
        return fsErr(e);
      }
    },
    fsFileWriteChunk(_rt: RilRuntime, handle: RilValue, data: RilValue): RilValue {
      const entry = openFiles.get(handle as bigint);
      if (!entry) return $err($mkTup([6n, $mkStr("file handle is closed or invalid")]));
      try {
        const bytes = ($unwrapDraft(data) as RilBytes).b;
        if (bytes.length === 0) return $ok(0n);
        const n = fs.writeSync(entry.fd, bytes, 0, bytes.length, entry.append ? null : entry.pos);
        if (entry.append) {
          entry.pos = fs.fstatSync(entry.fd).size;
        } else {
          entry.pos += n;
        }
        return $ok(BigInt(n));
      } catch (e) {
        return fsErr(e);
      }
    },
    fsFileWriteAt(
      _rt: RilRuntime,
      handle: RilValue,
      fileOffset: RilValue,
      data: RilValue,
    ): RilValue {
      const entry = openFiles.get(handle as bigint);
      if (!entry) return $err($mkTup([6n, $mkStr("file handle is closed or invalid")]));
      try {
        const off = Number(fileOffset);
        if (off < 0) return $err($mkTup([6n, $mkStr("negative file offset")]));
        const bytes = ($unwrapDraft(data) as RilBytes).b;
        if (bytes.length === 0) return $ok(0n);
        const n = fs.writeSync(entry.fd, bytes, 0, bytes.length, off);
        return $ok(BigInt(n));
      } catch (e) {
        return fsErr(e);
      }
    },
    fsFileSeek(_rt: RilRuntime, handle: RilValue, whence: RilValue, offset: RilValue): RilValue {
      const entry = openFiles.get(handle as bigint);
      if (!entry) return $err($mkTup([6n, $mkStr("file handle is closed or invalid")]));
      try {
        const w = Number(whence);
        const off = Number(offset);
        let next = 0;
        if (w === 0) next = off;
        else if (w === 1) next = entry.pos + off;
        else if (w === 2) next = fs.fstatSync(entry.fd).size + off;
        else return $err($mkTup([6n, $mkStr("invalid seek whence")]));
        if (next < 0) return $err($mkTup([6n, $mkStr("seek before start of file")]));
        entry.pos = next;
        return $ok(BigInt(next));
      } catch (e) {
        return fsErr(e);
      }
    },
    fsFileSetLen(_rt: RilRuntime, handle: RilValue, size: RilValue): RilValue {
      const entry = openFiles.get(handle as bigint);
      if (!entry) return $err($mkTup([6n, $mkStr("file handle is closed or invalid")]));
      try {
        fs.ftruncateSync(entry.fd, Number(size));
        return $ok($UNIT);
      } catch (e) {
        return fsErr(e);
      }
    },
    fsFileFlush(_rt: RilRuntime, handle: RilValue): RilValue {
      if (!openFiles.has(handle as bigint)) {
        return $err($mkTup([6n, $mkStr("file handle is closed or invalid")]));
      }
      return $ok($UNIT);
    },
    fsFileSync(_rt: RilRuntime, handle: RilValue): RilValue {
      const entry = openFiles.get(handle as bigint);
      if (!entry) return $err($mkTup([6n, $mkStr("file handle is closed or invalid")]));
      try {
        fs.fsyncSync(entry.fd);
        return $ok($UNIT);
      } catch (e) {
        return fsErr(e);
      }
    },
    fsFileMetadata(_rt: RilRuntime, handle: RilValue): RilValue {
      const entry = openFiles.get(handle as bigint);
      if (!entry) return $err($mkTup([6n, $mkStr("file handle is closed or invalid")]));
      try {
        return encodeStat(fs.fstatSync(entry.fd));
      } catch (e) {
        return fsErr(e);
      }
    },
    fsFileClose(_rt: RilRuntime, handle: RilValue): RilValue {
      const id = handle as bigint;
      const entry = openFiles.get(id);
      if (entry) {
        openFiles.delete(id);
        try {
          fs.closeSync(entry.fd);
        } catch {}
      }
      return $UNIT;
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
        if (r.error && errCode !== "ETIMEDOUT") return procErr(r.error);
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
        return procErr(e);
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
        return procErr(e);
      }
    },
    procWait(_rt: RilRuntime, handle: RilValue, timeoutMs: RilValue): RilValue | AwaitSignal {
      const hid = handle as bigint;
      const state = children.get(hid);
      if (!state) return $err($mkTup([3n, $mkStr("invalid child process handle")]));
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
              terminateChild(state);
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
          children.delete(hid);
          terminateChild(state);
        },
      };
    },
    procTryWait(_rt: RilRuntime, handle: RilValue): RilValue {
      const hid = handle as bigint;
      const state = children.get(hid);
      if (!state) return $err($mkTup([3n, $mkStr("invalid child process handle")]));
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
      if (!state) return $ok($UNIT);
      terminateChild(state);
      children.delete(hid);
      return $ok($UNIT);
    },
    procExec(): RilValue {
      return $err($mkTup([5n, $mkStr("Process::exec is not supported on Node.js target")]));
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
  });
});
