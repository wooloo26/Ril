// @ril/runtime/node — Node.js / Electron Main / Bun / Deno OS host adapter
import { spawn, spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { $err, $mkArr, $mkBytes, $mkMap, $mkStr, $mkTup, $NONE, $ok, $some, $UNIT, $unwrapDraft, } from "./values.js";
const startHr = process.hrtime.bigint();
const children = new Map();
let nextChildId = 1n;
function mapSignal(sig) {
    if (!sig)
        return $NONE;
    const code = os.constants.signals[sig];
    return code !== undefined ? $some(BigInt(code)) : $NONE;
}
function errMsg(e) {
    return e instanceof Error ? e.message : String(e);
}
export function createNodeHost() {
    return {
        printRaw(text) {
            process.stdout.write(text);
        },
        eprintRaw(text) {
            process.stderr.write(text);
        },
        print(_rt, v) {
            process.stdout.write($unwrapDraft(v).s);
            return $UNIT;
        },
        eprint(_rt, v) {
            process.stderr.write($unwrapDraft(v).s);
            return $UNIT;
        },
        readStdinBytes() {
            try {
                return $ok($mkBytes(fs.readFileSync(0)));
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        readStdinLine() {
            try {
                const chunks = [];
                const buf = Buffer.alloc(1);
                while (true) {
                    const n = fs.readSync(0, buf, 0, 1, null);
                    if (n === 0)
                        break;
                    const byte = buf[0];
                    chunks.push(byte);
                    if (byte === 0x0a)
                        break;
                }
                if (chunks.length === 0)
                    return $ok($NONE);
                return $ok($some($mkStr(Buffer.from(chunks).toString("utf8"))));
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        readStdinExact(_rt, count) {
            const n = Number(count);
            if (n < 0)
                return $err($mkStr("negative byte count"));
            try {
                const buf = Buffer.alloc(n);
                let off = 0;
                while (off < n) {
                    const r = fs.readSync(0, buf, off, n - off, null);
                    if (r === 0)
                        return $err($mkStr("unexpected EOF"));
                    off += r;
                }
                return $ok($mkBytes(new Uint8Array(buf)));
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        timeNowMs() {
            return (process.hrtime.bigint() - startHr) / 1000000n;
        },
        timeNowNs() {
            return process.hrtime.bigint() - startHr;
        },
        timeSleepMs(_rt, ms) {
            const dur = Number(ms);
            if (dur <= 0)
                return $UNIT;
            return {
                $rilAwait: true,
                promise: new Promise((resolve) => setTimeout(resolve, dur)),
                onResolve: () => $UNIT,
            };
        },
        envArgs() {
            return $mkArr(process.argv.slice(1).map($mkStr));
        },
        envVar(_rt, name) {
            const v = process.env[$unwrapDraft(name).s];
            return v === undefined ? $NONE : $some($mkStr(v));
        },
        envVars() {
            const entries = [];
            for (const [k, v] of Object.entries(process.env)) {
                if (v !== undefined)
                    entries.push([$mkStr(k), $mkStr(v)]);
            }
            return $mkMap(entries);
        },
        envCurrentDir() {
            try {
                return $ok($mkStr(process.cwd()));
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        fsReadBytes(_rt, p) {
            try {
                return $ok($mkBytes(new Uint8Array(fs.readFileSync($unwrapDraft(p).s))));
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        fsWriteBytes(_rt, p, data) {
            try {
                fs.writeFileSync($unwrapDraft(p).s, $unwrapDraft(data).b);
                return $ok($UNIT);
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        fsReadDir(_rt, p) {
            try {
                const entries = fs
                    .readdirSync($unwrapDraft(p).s, { withFileTypes: true })
                    .sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
                return $ok($mkArr(entries.map((d) => {
                    const kind = d.isFile() ? 0n : d.isDirectory() ? 1n : d.isSymbolicLink() ? 2n : 3n;
                    return $mkTup([$mkStr(d.name), kind]);
                })));
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        fsMetadata(_rt, p) {
            try {
                const st = fs.lstatSync($unwrapDraft(p).s);
                const kind = st.isFile() ? 0n : st.isDirectory() ? 1n : st.isSymbolicLink() ? 2n : 3n;
                const readonly = (st.mode & 0o222) === 0;
                return $ok($mkTup([kind, BigInt(st.size), readonly, BigInt(Math.trunc(st.mtimeMs))]));
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        fsCanonicalize(_rt, p) {
            try {
                return $ok($mkStr(fs.realpathSync($unwrapDraft(p).s)));
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        fsCreateDirAll(_rt, p) {
            try {
                fs.mkdirSync($unwrapDraft(p).s, { recursive: true });
                return $ok($UNIT);
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        fsRemoveFile(_rt, p) {
            try {
                fs.unlinkSync($unwrapDraft(p).s);
                return $ok($UNIT);
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        fsRemoveDirAll(_rt, p) {
            try {
                fs.rmSync($unwrapDraft(p).s, { recursive: true, force: false });
                return $ok($UNIT);
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        fsRename(_rt, from, to) {
            try {
                fs.renameSync($unwrapDraft(from).s, $unwrapDraft(to).s);
                return $ok($UNIT);
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        fsMakeTempDir(_rt, prefix) {
            try {
                const dir = fs.mkdtempSync(path.join(os.tmpdir(), $unwrapDraft(prefix).s));
                return $ok($mkStr(dir));
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        procRun(_rt, program, args, cwd, envMap, clearEnv, stdin, timeoutMs) {
            try {
                const env = clearEnv ? {} : { ...process.env };
                for (const [k, v] of $unwrapDraft(envMap).e) {
                    env[$unwrapDraft(k).s] = $unwrapDraft(v).s;
                }
                const cwdSum = $unwrapDraft(cwd);
                const timeoutSum = $unwrapDraft(timeoutMs);
                const opts = {
                    env,
                    input: Buffer.from($unwrapDraft(stdin).b),
                };
                if (cwdSum.tag === 1)
                    opts.cwd = $unwrapDraft(cwdSum.f[0]).s;
                if (timeoutSum.tag === 1)
                    opts.timeout = Number(timeoutSum.f[0]);
                const r = spawnSync($unwrapDraft(program).s, $unwrapDraft(args).e.map((x) => $unwrapDraft(x).s), opts);
                const errCode = r.error?.code;
                if (r.error && errCode !== "ETIMEDOUT")
                    return $err($mkStr(r.error.message));
                const timedOut = errCode === "ETIMEDOUT";
                const stdoutBuf = Buffer.isBuffer(r.stdout) ? new Uint8Array(r.stdout) : new Uint8Array();
                const stderrBuf = Buffer.isBuffer(r.stderr) ? new Uint8Array(r.stderr) : new Uint8Array();
                return $ok($mkTup([
                    BigInt(r.status ?? -1),
                    mapSignal(r.signal),
                    timedOut,
                    $mkBytes(stdoutBuf),
                    $mkBytes(stderrBuf),
                ]));
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        procExit(rt, code) {
            rt.setExit(Number(code));
            return $UNIT;
        },
        procSpawn(_rt, program, args, cwd, envMap, clearEnv, stdin) {
            try {
                const env = clearEnv ? {} : { ...process.env };
                for (const [k, v] of $unwrapDraft(envMap).e) {
                    env[$unwrapDraft(k).s] = $unwrapDraft(v).s;
                }
                const cwdSum = $unwrapDraft(cwd);
                const spawnOpts = { env };
                if (cwdSum.tag === 1)
                    spawnOpts.cwd = $unwrapDraft(cwdSum.f[0]).s;
                const child = spawn($unwrapDraft(program).s, $unwrapDraft(args).e.map((x) => $unwrapDraft(x).s), spawnOpts);
                const state = {
                    child,
                    stdout: [],
                    stderr: [],
                    done: false,
                    status: -1,
                    signal: null,
                    waitResolve: null,
                };
                child.stdout?.on("data", (d) => state.stdout.push(d));
                child.stderr?.on("data", (d) => state.stderr.push(d));
                child.on("close", (code, sig) => {
                    state.done = true;
                    state.status = code ?? -1;
                    state.signal = sig;
                    if (state.waitResolve)
                        state.waitResolve();
                });
                const stdinBytes = $unwrapDraft(stdin).b;
                if (stdinBytes.length > 0)
                    child.stdin?.write(Buffer.from(stdinBytes));
                child.stdin?.end();
                const id = nextChildId++;
                children.set(id, state);
                return $ok(id);
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        procWait(_rt, handle, timeoutMs) {
            const hid = handle;
            const state = children.get(hid);
            if (!state)
                return $err($mkStr("invalid child process handle"));
            const pack = (timedOut) => $ok($mkTup([
                BigInt(state.status),
                mapSignal(state.signal),
                timedOut,
                $mkBytes(new Uint8Array(Buffer.concat(state.stdout))),
                $mkBytes(new Uint8Array(Buffer.concat(state.stderr))),
            ]));
            if (state.done) {
                children.delete(hid);
                return pack(false);
            }
            const timeoutSum = $unwrapDraft(timeoutMs);
            return {
                $rilAwait: true,
                promise: new Promise((resolve) => {
                    let timer = null;
                    if (timeoutSum.tag === 1) {
                        timer = setTimeout(() => {
                            state.child.kill("SIGKILL");
                            resolve(true);
                        }, Number(timeoutSum.f[0]));
                    }
                    state.waitResolve = () => {
                        if (timer)
                            clearTimeout(timer);
                        resolve(false);
                    };
                }),
                onResolve: (timedOut) => {
                    children.delete(hid);
                    return pack(Boolean(timedOut));
                },
            };
        },
        procTryWait(_rt, handle) {
            const hid = handle;
            const state = children.get(hid);
            if (!state)
                return $err($mkStr("invalid child process handle"));
            if (!state.done)
                return $ok($NONE);
            children.delete(hid);
            return $ok($some($mkTup([
                BigInt(state.status),
                mapSignal(state.signal),
                false,
                $mkBytes(new Uint8Array(Buffer.concat(state.stdout))),
                $mkBytes(new Uint8Array(Buffer.concat(state.stderr))),
            ])));
        },
        procKill(_rt, handle) {
            const hid = handle;
            const state = children.get(hid);
            if (!state)
                return $err($mkStr("invalid child process handle"));
            state.child.kill("SIGKILL");
            children.delete(hid);
            return $ok($UNIT);
        },
        testIndex() {
            const raw = process.env["__TEST_INDEX"];
            return raw ? BigInt(Number.parseInt(raw, 10) || 0) : 0n;
        },
    };
}
//# sourceMappingURL=host_node.js.map
