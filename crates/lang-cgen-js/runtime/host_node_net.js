// @ril/runtime/host_node_net — Node.js DNS, TCP, UDP, and Unix socket host adapter.
import dgram from "node:dgram";
import dns from "node:dns/promises";
import net from "node:net";
import { registerNodeHostExtender } from "./host_node_core.js";
import { $err, $mkArr, $mkBytes, $mkStr, $mkTup, $ok, $UNIT, $unwrapDraft, } from "./values.js";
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
registerNodeHostExtender((adapter) => {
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
            split: false,
            readerOpen: true,
            writerOpen: true,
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
    Object.assign(adapter, {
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
                    socket = net.createConnection({ host: h, port: p, allowHalfOpen: true });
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
            const server = net.createServer({ allowHalfOpen: true });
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
            return adapter.netTcpListen(rt, host, port);
        },
        netTcpSetOptions(_rt, streamId, nodelay, _sendBuf, _recvBuf, keepAliveMs) {
            const st = tcpStreams.get(streamId);
            if (!st || st.closed)
                return $err(10n);
            try {
                st.socket.setNoDelay(Boolean(nodelay));
                const ka = Number(keepAliveMs);
                if (ka === 0) {
                    st.socket.setKeepAlive(false);
                }
                else if (ka > 0) {
                    st.socket.setKeepAlive(true, ka);
                }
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
            if (!st || st.closed || !st.readerOpen)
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
                    if (st.closed || !st.readerOpen) {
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
        netTcpReadBuf(rt, streamId, bufHandle, offset, count) {
            const st = tcpStreams.get(streamId);
            if (!st || st.closed || !st.readerOpen)
                return $err(10n);
            const entry = rt.sysBufs.get(Number(bufHandle));
            if (!entry || !(entry.typed instanceof Uint8Array))
                return $err(8n);
            const off = Number(offset);
            const cnt = Number(count);
            if (!Number.isFinite(off) ||
                !Number.isFinite(cnt) ||
                off < 0 ||
                cnt < 0 ||
                off + cnt > entry.len) {
                return $err(8n);
            }
            if (cnt === 0)
                return $ok(0n);
            const dst = entry.typed;
            const copyOut = (chunk) => {
                dst.set(chunk, off);
                return $ok(BigInt(chunk.byteLength));
            };
            if (st.chunks.length > 0) {
                return copyOut(consumeTcpBytes(st, cnt));
            }
            if (st.errCode !== null) {
                const code = st.errCode;
                st.errCode = null;
                return $err(code);
            }
            if (st.eof)
                return $ok(0n);
            const promise = new Promise((resolve) => {
                st.readWaiter = () => {
                    if (st.closed || !st.readerOpen) {
                        resolve($err(10n));
                    }
                    else if (st.chunks.length > 0) {
                        resolve(copyOut(consumeTcpBytes(st, cnt)));
                    }
                    else if (st.errCode !== null) {
                        const code = st.errCode;
                        st.errCode = null;
                        resolve($err(code));
                    }
                    else {
                        resolve($ok(0n));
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
            if (!st || st.closed || !st.writerOpen)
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
        netTcpWriteSlice(_rt, streamId, data, offset, count) {
            const st = tcpStreams.get(streamId);
            if (!st || st.closed || !st.writerOpen)
                return $err(10n);
            const bytes = $unwrapDraft(data).b;
            const off = Number(offset);
            const cnt = Number(count);
            if (!Number.isFinite(off) ||
                !Number.isFinite(cnt) ||
                off < 0 ||
                cnt < 0 ||
                off + cnt > bytes.byteLength) {
                return $err(8n);
            }
            if (cnt === 0)
                return $ok(0n);
            const sub = bytes.subarray(off, off + cnt);
            const promise = new Promise((resolve) => {
                try {
                    st.socket.write(Buffer.from(sub.buffer, sub.byteOffset, sub.byteLength), (err) => {
                        if (err)
                            resolve($err(mapNetErr(err)));
                        else
                            resolve($ok(BigInt(sub.byteLength)));
                    });
                }
                catch (e) {
                    resolve($err(mapNetErr(e)));
                }
            });
            return { $rilAwait: true, promise };
        },
        netTcpSplit(_rt, streamId) {
            const st = tcpStreams.get(streamId);
            if (st && !st.closed && !st.split) {
                st.split = true;
                st.readerOpen = true;
                st.writerOpen = true;
            }
            return $UNIT;
        },
        netTcpReunite(_rt, readerId, writerId) {
            const rid = readerId;
            const wid = writerId;
            if (rid !== wid)
                return false;
            const st = tcpStreams.get(rid);
            if (!st || st.closed || !st.split || !st.readerOpen || !st.writerOpen)
                return false;
            st.split = false;
            return true;
        },
        netTcpShutdown(_rt, streamId, how) {
            const st = tcpStreams.get(streamId);
            if (!st || st.closed)
                return $err(10n);
            const h = Number(how);
            try {
                if (h === 0) {
                    if (!st.readerOpen)
                        return $err(10n);
                    st.eof = true;
                    st.socket.pause();
                    const w = st.readWaiter;
                    st.readWaiter = null;
                    if (w)
                        w();
                    return $ok($UNIT);
                }
                if (h === 1) {
                    if (!st.writerOpen)
                        return $err(10n);
                    st.socket.end();
                    return $ok($UNIT);
                }
                if (h === 2) {
                    st.eof = true;
                    st.socket.end();
                    st.socket.pause();
                    const w = st.readWaiter;
                    st.readWaiter = null;
                    if (w)
                        w();
                    return $ok($UNIT);
                }
                return $err(8n);
            }
            catch (e) {
                return $err(mapNetErr(e));
            }
        },
        netTcpClose(_rt, streamId) {
            const id = streamId;
            const st = tcpStreams.get(id);
            if (st) {
                st.closed = true;
                st.readerOpen = false;
                st.writerOpen = false;
                tcpStreams.delete(id);
                const w = st.readWaiter;
                st.readWaiter = null;
                st.socket.destroy();
                if (w)
                    w();
            }
            return $UNIT;
        },
        netTcpCloseReader(_rt, readerId) {
            const id = readerId;
            const st = tcpStreams.get(id);
            if (st) {
                st.readerOpen = false;
                const w = st.readWaiter;
                st.readWaiter = null;
                if (w)
                    w();
                if (!st.split || !st.writerOpen) {
                    st.closed = true;
                    tcpStreams.delete(id);
                    st.socket.destroy();
                }
            }
            return $UNIT;
        },
        netTcpCloseWriter(_rt, writerId) {
            const id = writerId;
            const st = tcpStreams.get(id);
            if (st) {
                st.writerOpen = false;
                if (!st.split || !st.readerOpen) {
                    st.closed = true;
                    tcpStreams.delete(id);
                    const w = st.readWaiter;
                    st.readWaiter = null;
                    st.socket.destroy();
                    if (w)
                        w();
                }
                else {
                    try {
                        st.socket.end();
                    }
                    catch {
                        // ignore
                    }
                }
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
        netTcpStreamLocalAddr(_rt, streamId) {
            const st = tcpStreams.get(streamId);
            if (!st || st.closed)
                return $err(10n);
            const addr = st.socket.localAddress;
            const port = st.socket.localPort;
            if (!addr || typeof port !== "number")
                return $err(9n);
            return $ok($mkTup([$mkStr(addr), BigInt(port)]));
        },
        netTcpStreamPeerAddr(_rt, streamId) {
            const st = tcpStreams.get(streamId);
            if (!st || st.closed)
                return $err(10n);
            const addr = st.socket.remoteAddress;
            const port = st.socket.remotePort;
            if (!addr || typeof port !== "number")
                return $err(9n);
            return $ok($mkTup([$mkStr(addr), BigInt(port)]));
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
                const s = net.createConnection({ path: sockPath, allowHalfOpen: true });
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
            const server = net.createServer({ allowHalfOpen: true });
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
            return adapter.netTcpRead(rt, streamId, maxBytes);
        },
        netUnixWrite(rt, streamId, data) {
            return adapter.netTcpWrite(rt, streamId, data);
        },
        netUnixClose(rt, streamId) {
            return adapter.netTcpClose(rt, streamId);
        },
        netUnixListenerClose(rt, listenerId) {
            return adapter.netTcpListenerClose(rt, listenerId);
        },
    });
});
