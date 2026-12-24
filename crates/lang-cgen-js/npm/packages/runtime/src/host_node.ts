// @ril/runtime/node — Node.js / Electron Main / Bun / Deno OS host adapter

import { type ChildProcess, spawn, spawnSync } from "node:child_process";
import fs from "node:fs";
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

function mapSignal(sig: NodeJS.Signals | null): RilSum {
  if (!sig) return $NONE;
  const code = (os.constants.signals as Record<string, number | undefined>)[sig];
  return code !== undefined ? $some(BigInt(code)) : $NONE;
}

function errMsg(e: unknown): string {
  return e instanceof Error ? e.message : String(e);
}

export function createNodeHost(): RilHostAdapter {
  const startHr: bigint = process.hrtime.bigint();
  const children: Map<bigint, ChildState> = new Map();
  let nextChildId = 1n;

  return {
    printRaw(text: string): void {
      process.stdout.write(text);
    },
    eprintRaw(text: string): void {
      process.stderr.write(text);
    },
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
    timeNowMs(): bigint {
      return (process.hrtime.bigint() - startHr) / 1_000_000n;
    },
    timeNowNs(): bigint {
      return process.hrtime.bigint() - startHr;
    },
    timeSleepMs(_rt: RilRuntime, ms: RilValue): RilValue | AwaitSignal {
      const dur = Number(ms);
      if (dur <= 0) return $UNIT;
      return {
        $rilAwait: true,
        promise: new Promise<void>((resolve) => setTimeout(resolve, dur)),
        onResolve: (): RilValue => $UNIT,
      };
    },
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
      return {
        $rilAwait: true,
        promise: new Promise<boolean>((resolve) => {
          let timer: ReturnType<typeof setTimeout> | null = null;
          if (timeoutSum.tag === 1) {
            timer = setTimeout(() => {
              state.child.kill("SIGKILL");
              resolve(true);
            }, Number(timeoutSum.f[0]));
          }
          state.waitResolve = () => {
            if (timer) clearTimeout(timer);
            resolve(false);
          };
        }),
        onResolve: (timedOut: unknown): RilValue => {
          children.delete(hid);
          return pack(Boolean(timedOut));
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
    testIndex(): bigint {
      const raw = process.env["__TEST_INDEX"];
      return raw ? BigInt(Number.parseInt(raw, 10) || 0) : 0n;
    },
  };
}
