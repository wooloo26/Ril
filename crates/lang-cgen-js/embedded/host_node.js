// @ril/runtime/node — Node.js / Electron Main / Bun / Deno OS host adapter
import { spawn, spawnSync } from "node:child_process";
import dgram from "node:dgram";
import dns from "node:dns/promises";
import fs from "node:fs";
import net from "node:net";
import os from "node:os";
import path from "node:path";
import { $err, $mkArr, $mkBytes, $mkMap, $mkStr, $mkTup, $NONE, $ok, $some, $UNIT, $unwrapDraft, } from "./values.js";
// @ril-section: OS_HOST
function mapSignal(sig) {
    if (!sig)
        return $NONE;
    const code = os.constants.signals[sig];
    return code !== undefined ? $some(BigInt(code)) : $NONE;
}
// @ril-end-section
// @ril-section: STDIO | OS_HOST
function errMsg(e) {
    return e instanceof Error ? e.message : String(e);
}
// @ril-end-section
// @ril-section: NET
function mapNetErr(e) {
    const err = e;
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
// @ril-end-section
export function createNodeHost() {
    // @ril-section: TIME
    const startHr = process.hrtime.bigint();
    // @ril-end-section
    // @ril-section: OS_HOST
    const children = new Map();
    let nextChildId = 1n;
    // @ril-end-section
    // @ril-section: CONC
    const SIG_NAMES = [
        "SIGINT",
        "SIGTERM",
        "SIGHUP",
        "SIGUSR1",
        "SIGUSR2",
    ];
    let sigRefCount = 0;
    let nextSigToken = 1n;
    const sigPending = [0, 0, 0, 0, 0];
    const sigWaiters = [[], [], [], [], []];
    const sigHandlers = [];
    // @ril-end-section
    // @ril-section: NET
    const tcpStreams = new Map();
    const tcpListeners = new Map();
    const udpSockets = new Map();
    let nextNetId = 1n;
    function attachTcpStream(socket) {
        const id = nextNetId++;
        const st = {
            socket,
            chunks: [],
            eof: false,
            closed: false,
            errCode: null,
            readWaiter: null,
        };
        const wake = () => {
            const w = st.readWaiter;
            st.readWaiter = null;
            if (w)
                w();
        };
        socket.on("data", (buf) => {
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
        socket.on("error", (err) => {
            if (st.errCode === null)
                st.errCode = mapNetErr(err);
            wake();
        });
        tcpStreams.set(id, st);
        return id;
    }
    function consumeTcpBytes(st, maxBytes) {
        if (maxBytes <= 0 || st.chunks.length === 0)
            return new Uint8Array(0);
        const first = st.chunks[0];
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
        printRaw(text) {
            process.stdout.write(text);
        },
        eprintRaw(text) {
            process.stderr.write(text);
        },
        // @ril-section: STDIO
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
        // @ril-end-section
        // @ril-section: TIME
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
            let timer = null;
            const promise = new Promise((resolve) => {
                timer = setTimeout(() => {
                    timer = null;
                    resolve();
                }, dur);
            });
            return {
                $rilAwait: true,
                promise,
                onResolve: () => $UNIT,
                cancel: () => {
                    if (timer !== null) {
                        clearTimeout(timer);
                        timer = null;
                    }
                },
            };
        },
        // @ril-end-section
        // @ril-section: OS_HOST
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
        fsReadLink(_rt, p) {
            try {
                return $ok($mkStr(fs.readlinkSync($unwrapDraft(p).s)));
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        fsSymlink(_rt, target, link) {
            try {
                fs.symlinkSync($unwrapDraft(target).s, $unwrapDraft(link).s);
                return $ok($UNIT);
            }
            catch (e) {
                return $err($mkStr(errMsg(e)));
            }
        },
        fsSync(_rt, p) {
            const ps = $unwrapDraft(p).s;
            let fd = -1;
            try {
                fd = fs.openSync(ps, "r");
                fs.fsyncSync(fd);
                return $ok($UNIT);
            }
            catch (e) {
                const code = e?.code;
                if (code === "EISDIR" || code === "EINVAL" || code === "EPERM") {
                    if (fs.existsSync(ps))
                        return $ok($UNIT);
                }
                return $err($mkStr(errMsg(e)));
            }
            finally {
                if (fd >= 0) {
                    try {
                        fs.closeSync(fd);
                    }
                    catch { }
                }
            }
        },
        fsSetMode(_rt, p, mode) {
            try {
                fs.chmodSync($unwrapDraft(p).s, Number(mode));
                return $ok($UNIT);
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
            let timer = null;
            return {
                $rilAwait: true,
                promise: new Promise((resolve) => {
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
                onResolve: (timedOut) => {
                    children.delete(hid);
                    return pack(Boolean(timedOut));
                },
                cancel: () => {
                    if (timer) {
                        clearTimeout(timer);
                        timer = null;
                    }
                    state.waitResolve = null;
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
        procExec() {
            return $err($mkStr("Process::exec is not supported on Node.js target"));
        },
        // @ril-end-section
        // @ril-section: CONC
        procSignalEnter() {
            if (sigRefCount === 0) {
                for (let i = 0; i < SIG_NAMES.length; i++) {
                    sigPending[i] = 0;
                    const idx = i;
                    const fn = () => {
                        const waiter = sigWaiters[idx].shift();
                        if (waiter) {
                            waiter();
                        }
                        else {
                            sigPending[idx] = (sigPending[idx] ?? 0) + 1;
                        }
                    };
                    sigHandlers[i] = fn;
                    try {
                        process.on(SIG_NAMES[i], fn);
                    }
                    catch {
                        // Some POSIX signals (e.g. SIGUSR1 on Windows) may be unavailable.
                    }
                }
            }
            sigRefCount++;
            return nextSigToken++;
        },
        procSignalWait(_rt, code) {
            const idx = Number(code);
            if (idx < 0 || idx >= SIG_NAMES.length)
                return $UNIT;
            if ((sigPending[idx] ?? 0) > 0) {
                sigPending[idx] = sigPending[idx] - 1;
                return $UNIT;
            }
            let waiterFn = null;
            const promise = new Promise((resolve) => {
                waiterFn = resolve;
                sigWaiters[idx].push(resolve);
            });
            return {
                $rilAwait: true,
                promise,
                onResolve: () => $UNIT,
                cancel: () => {
                    if (waiterFn) {
                        const pos = sigWaiters[idx].indexOf(waiterFn);
                        if (pos >= 0)
                            sigWaiters[idx].splice(pos, 1);
                        waiterFn = null;
                    }
                },
            };
        },
        procSignalExit() {
            if (sigRefCount <= 0)
                return $UNIT;
            sigRefCount--;
            if (sigRefCount === 0) {
                for (let i = 0; i < SIG_NAMES.length; i++) {
                    const fn = sigHandlers[i];
                    if (fn) {
                        try {
                            process.removeListener(SIG_NAMES[i], fn);
                        }
                        catch {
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
        netDnsResolve(_rt, host) {
            const hostname = $unwrapDraft(host).s;
            return {
                $rilAwait: true,
                promise: dns
                    .lookup(hostname, { all: true })
                    .then((entries) => {
                    const seen = [];
                    for (const entry of entries) {
                        if (!seen.includes(entry.address))
                            seen.push(entry.address);
                    }
                    return $ok($mkArr(seen.map($mkStr)));
                })
                    .catch((e) => $err(mapNetErr(e))),
            };
        },
        netTcpConnect(_rt, host, port) {
            const h = $unwrapDraft(host).s;
            const p = Number(port);
            let socket = null;
            const promise = new Promise((resolve) => {
                try {
                    socket = net.createConnection({ host: h, port: p });
                }
                catch (e) {
                    resolve($err(mapNetErr(e)));
                    return;
                }
                const s = socket;
                let settled = false;
                const onConnect = () => {
                    if (settled)
                        return;
                    settled = true;
                    s.removeListener("error", onError);
                    const id = attachTcpStream(s);
                    resolve($ok(id));
                };
                const onError = (err) => {
                    if (settled)
                        return;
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
                cancel: () => {
                    if (socket)
                        socket.destroy();
                },
            };
        },
        netTcpListen(_rt, host, port) {
            const h = $unwrapDraft(host).s;
            const p = Number(port);
            const server = net.createServer();
            const st = {
                server,
                queue: [],
                waiters: [],
                closed: false,
            };
            server.on("connection", (sock) => {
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
                }
                else {
                    st.queue.push(sock);
                }
            });
            const promise = new Promise((resolve) => {
                let settled = false;
                const onListen = () => {
                    if (settled)
                        return;
                    settled = true;
                    server.removeListener("error", onError);
                    const lid = nextNetId++;
                    tcpListeners.set(lid, st);
                    resolve($ok(lid));
                };
                const onError = (err) => {
                    if (settled)
                        return;
                    settled = true;
                    server.removeListener("listening", onListen);
                    server.close();
                    resolve($err(mapNetErr(err)));
                };
                server.once("listening", onListen);
                server.once("error", onError);
                try {
                    server.listen(p, h);
                }
                catch (e) {
                    onError(e);
                }
            });
            return {
                $rilAwait: true,
                promise,
                cancel: () => {
                    st.closed = true;
                    server.close();
                },
            };
        },
        netTcpListenOpts(rt, host, port, _reuseAddr) {
            return this.netTcpListen(rt, host, port);
        },
        netTcpSetOptions(_rt, streamId, nodelay, _sendBuf, _recvBuf) {
            const st = tcpStreams.get(streamId);
            if (!st || st.closed)
                return $err(10n);
            try {
                st.socket.setNoDelay(Boolean(nodelay));
                return $ok($UNIT);
            }
            catch (e) {
                return $err(mapNetErr(e));
            }
        },
        netTcpAccept(_rt, listenerId) {
            const st = tcpListeners.get(listenerId);
            if (!st || st.closed)
                return $err(10n);
            const queued = st.queue.shift();
            if (queued) {
                const sid = attachTcpStream(queued);
                const peerHost = queued.remoteAddress ?? "127.0.0.1";
                const peerPort = queued.remotePort ?? 0;
                return $ok($mkTup([sid, $mkStr(peerHost), BigInt(peerPort)]));
            }
            let waiterFn = null;
            const promise = new Promise((resolve) => {
                waiterFn = resolve;
                st.waiters.push(resolve);
            });
            return {
                $rilAwait: true,
                promise,
                cancel: () => {
                    if (waiterFn) {
                        const idx = st.waiters.indexOf(waiterFn);
                        if (idx >= 0)
                            st.waiters.splice(idx, 1);
                        waiterFn = null;
                    }
                },
            };
        },
        netTcpRead(_rt, streamId, maxBytes) {
            const st = tcpStreams.get(streamId);
            if (!st || st.closed)
                return $err(10n);
            const limit = Math.max(0, Number(maxBytes));
            if (limit === 0)
                return $ok($mkBytes(new Uint8Array(0)));
            if (st.chunks.length > 0) {
                return $ok($mkBytes(consumeTcpBytes(st, limit)));
            }
            if (st.errCode !== null) {
                const code = st.errCode;
                st.errCode = null;
                return $err(code);
            }
            if (st.eof)
                return $ok($mkBytes(new Uint8Array(0)));
            const promise = new Promise((resolve) => {
                st.readWaiter = () => {
                    if (st.closed) {
                        resolve($err(10n));
                    }
                    else if (st.chunks.length > 0) {
                        resolve($ok($mkBytes(consumeTcpBytes(st, limit))));
                    }
                    else if (st.errCode !== null) {
                        const code = st.errCode;
                        st.errCode = null;
                        resolve($err(code));
                    }
                    else {
                        resolve($ok($mkBytes(new Uint8Array(0))));
                    }
                };
            });
            return {
                $rilAwait: true,
                promise,
                cancel: () => {
                    st.readWaiter = null;
                },
            };
        },
        netTcpWrite(_rt, streamId, data) {
            const st = tcpStreams.get(streamId);
            if (!st || st.closed)
                return $err(10n);
            const bytes = $unwrapDraft(data).b;
            const promise = new Promise((resolve) => {
                try {
                    st.socket.write(Buffer.from(bytes), (err) => {
                        if (err)
                            resolve($err(mapNetErr(err)));
                        else
                            resolve($ok(BigInt(bytes.byteLength)));
                    });
                }
                catch (e) {
                    resolve($err(mapNetErr(e)));
                }
            });
            return { $rilAwait: true, promise };
        },
        netTcpClose(_rt, streamId) {
            const id = streamId;
            const st = tcpStreams.get(id);
            if (st) {
                st.closed = true;
                tcpStreams.delete(id);
                const w = st.readWaiter;
                st.readWaiter = null;
                st.socket.destroy();
                if (w)
                    w();
            }
            return $UNIT;
        },
        netTcpListenerClose(_rt, listenerId) {
            const id = listenerId;
            const st = tcpListeners.get(id);
            if (st) {
                st.closed = true;
                tcpListeners.delete(id);
                for (const s of st.queue.splice(0))
                    s.destroy();
                for (const w of st.waiters.splice(0))
                    w($err(10n));
                st.server.close();
            }
            return $UNIT;
        },
        netTcpLocalAddr(_rt, listenerId) {
            const st = tcpListeners.get(listenerId);
            if (!st || st.closed)
                return $err(10n);
            const addr = st.server.address();
            if (!addr || typeof addr === "string")
                return $err(9n);
            return $ok($mkTup([$mkStr(addr.address), BigInt(addr.port)]));
        },
        netUdpBind(_rt, host, port) {
            const h = $unwrapDraft(host).s;
            const p = Number(port);
            const sock = dgram.createSocket(h.includes(":") ? "udp6" : "udp4");
            const st = {
                socket: sock,
                queue: [],
                waiters: [],
                closed: false,
            };
            sock.on("message", (msg, rinfo) => {
                if (st.closed)
                    return;
                const payload = new Uint8Array(msg.buffer, msg.byteOffset, msg.byteLength);
                const waiter = st.waiters.shift();
                if (waiter) {
                    waiter($ok($mkTup([$mkBytes(payload), $mkStr(rinfo.address), BigInt(rinfo.port)])));
                }
                else {
                    st.queue.push({ data: payload, host: rinfo.address, port: rinfo.port });
                }
            });
            const promise = new Promise((resolve) => {
                let settled = false;
                const onListen = () => {
                    if (settled)
                        return;
                    settled = true;
                    sock.removeListener("error", onError);
                    const sid = nextNetId++;
                    udpSockets.set(sid, st);
                    resolve($ok(sid));
                };
                const onError = (err) => {
                    if (settled)
                        return;
                    settled = true;
                    sock.removeListener("listening", onListen);
                    try {
                        sock.close();
                    }
                    catch {
                        // ignore
                    }
                    resolve($err(mapNetErr(err)));
                };
                sock.once("listening", onListen);
                sock.once("error", onError);
                try {
                    sock.bind(p, h);
                }
                catch (e) {
                    onError(e);
                }
            });
            return {
                $rilAwait: true,
                promise,
                cancel: () => {
                    st.closed = true;
                    try {
                        sock.close();
                    }
                    catch {
                        // ignore
                    }
                },
            };
        },
        netUdpSendTo(_rt, sockId, data, host, port) {
            const st = udpSockets.get(sockId);
            if (!st || st.closed)
                return $err(10n);
            const bytes = $unwrapDraft(data).b;
            const h = $unwrapDraft(host).s;
            const p = Number(port);
            const promise = new Promise((resolve) => {
                try {
                    st.socket.send(Buffer.from(bytes), p, h, (err, sent) => {
                        if (err)
                            resolve($err(mapNetErr(err)));
                        else
                            resolve($ok(BigInt(sent)));
                    });
                }
                catch (e) {
                    resolve($err(mapNetErr(e)));
                }
            });
            return { $rilAwait: true, promise };
        },
        netUdpRecvFrom(_rt, sockId, maxBytes) {
            const st = udpSockets.get(sockId);
            if (!st || st.closed)
                return $err(10n);
            const limit = Math.max(0, Number(maxBytes));
            const queued = st.queue.shift();
            if (queued) {
                const sliced = queued.data.byteLength > limit ? queued.data.slice(0, limit) : queued.data;
                return $ok($mkTup([$mkBytes(sliced), $mkStr(queued.host), BigInt(queued.port)]));
            }
            let waiterFn = null;
            const promise = new Promise((resolve) => {
                waiterFn = (raw) => {
                    const sum = raw;
                    if (sum.tag === 0 && sum.f.length === 1) {
                        const tup = sum.f[0];
                        const rb = tup.f[0];
                        if (rb.b.byteLength > limit) {
                            resolve($ok($mkTup([$mkBytes(rb.b.slice(0, limit)), tup.f[1], tup.f[2]])));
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
                cancel: () => {
                    if (waiterFn) {
                        const idx = st.waiters.indexOf(waiterFn);
                        if (idx >= 0)
                            st.waiters.splice(idx, 1);
                        waiterFn = null;
                    }
                },
            };
        },
        netUdpClose(_rt, sockId) {
            const id = sockId;
            const st = udpSockets.get(id);
            if (st) {
                st.closed = true;
                udpSockets.delete(id);
                for (const w of st.waiters.splice(0))
                    w($err(10n));
                try {
                    st.socket.close();
                }
                catch {
                    // ignore
                }
            }
            return $UNIT;
        },
        netUdpLocalAddr(_rt, sockId) {
            const st = udpSockets.get(sockId);
            if (!st || st.closed)
                return $err(10n);
            try {
                const addr = st.socket.address();
                return $ok($mkTup([$mkStr(addr.address), BigInt(addr.port)]));
            }
            catch (e) {
                return $err(mapNetErr(e));
            }
        },
        netUnixConnect(_rt, p) {
            const sockPath = $unwrapDraft(p).s;
            let socket = null;
            const promise = new Promise((resolve) => {
                let settled = false;
                const s = net.createConnection({ path: sockPath });
                socket = s;
                const onConnect = () => {
                    if (settled)
                        return;
                    settled = true;
                    s.removeListener("error", onError);
                    resolve($ok(attachTcpStream(s)));
                };
                const onError = (err) => {
                    if (settled)
                        return;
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
                cancel: () => {
                    if (socket)
                        socket.destroy();
                },
            };
        },
        netUnixListen(_rt, p) {
            const sockPath = $unwrapDraft(p).s;
            const server = net.createServer();
            const st = {
                server,
                queue: [],
                waiters: [],
                closed: false,
            };
            server.on("connection", (sock) => {
                if (st.closed) {
                    sock.destroy();
                    return;
                }
                const waiter = st.waiters.shift();
                if (waiter) {
                    waiter($ok(attachTcpStream(sock)));
                }
                else {
                    st.queue.push(sock);
                }
            });
            const promise = new Promise((resolve) => {
                let settled = false;
                const onListen = () => {
                    if (settled)
                        return;
                    settled = true;
                    server.removeListener("error", onError);
                    const lid = nextNetId++;
                    tcpListeners.set(lid, st);
                    resolve($ok(lid));
                };
                const onError = (err) => {
                    if (settled)
                        return;
                    settled = true;
                    server.removeListener("listening", onListen);
                    server.close();
                    resolve($err(mapNetErr(err)));
                };
                server.once("listening", onListen);
                server.once("error", onError);
                try {
                    server.listen(sockPath);
                }
                catch (e) {
                    onError(e);
                }
            });
            return {
                $rilAwait: true,
                promise,
                cancel: () => {
                    st.closed = true;
                    server.close();
                },
            };
        },
        netUnixAccept(_rt, listenerId) {
            const st = tcpListeners.get(listenerId);
            if (!st || st.closed)
                return $err(10n);
            const queued = st.queue.shift();
            if (queued) {
                return $ok(attachTcpStream(queued));
            }
            let waiterFn = null;
            const promise = new Promise((resolve) => {
                waiterFn = resolve;
                st.waiters.push(resolve);
            });
            return {
                $rilAwait: true,
                promise,
                cancel: () => {
                    if (waiterFn) {
                        const idx = st.waiters.indexOf(waiterFn);
                        if (idx >= 0)
                            st.waiters.splice(idx, 1);
                        waiterFn = null;
                    }
                },
            };
        },
        netUnixRead(rt, streamId, maxBytes) {
            return this.netTcpRead(rt, streamId, maxBytes);
        },
        netUnixWrite(rt, streamId, data) {
            return this.netTcpWrite(rt, streamId, data);
        },
        netUnixClose(rt, streamId) {
            return this.netTcpClose(rt, streamId);
        },
        netUnixListenerClose(rt, listenerId) {
            return this.netTcpListenerClose(rt, listenerId);
        },
        // @ril-end-section
        testIndex() {
            const raw = process.env["__TEST_INDEX"];
            return raw ? BigInt(Number.parseInt(raw, 10) || 0) : 0n;
        },
    };
}
