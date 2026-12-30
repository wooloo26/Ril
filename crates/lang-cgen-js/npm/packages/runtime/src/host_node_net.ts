// @ril/runtime/host_node_net — Node.js DNS, TCP, UDP, and Unix socket host adapter.

import dgram from "node:dgram";
import dns from "node:dns/promises";
import net from "node:net";
import { registerNodeHostExtender } from "./host_node_core.ts";
import {
  $err,
  $mkArr,
  $mkBytes,
  $mkStr,
  $mkTup,
  $ok,
  $UNIT,
  $unwrapDraft,
  type RilBytes,
  type RilStr,
  type RilSum,
  type RilValue,
} from "./values.ts";
import type { AwaitSignal, RilHostAdapter, RilRuntime } from "./vm_core.ts";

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
  split: boolean;
  readerOpen: boolean;
  writerOpen: boolean;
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

registerNodeHostExtender((adapter: RilHostAdapter): void => {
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
      split: false,
      readerOpen: true,
      writerOpen: true,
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

  Object.assign(adapter, {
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
          socket = net.createConnection({ host: h, port: p, allowHalfOpen: true });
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
      const server = net.createServer({ allowHalfOpen: true });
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
      return adapter.netTcpListen!(rt, host, port);
    },
    netTcpSetOptions(
      _rt: RilRuntime,
      streamId: RilValue,
      nodelay: RilValue,
      _sendBuf: RilValue,
      _recvBuf: RilValue,
      keepAliveMs: RilValue,
    ): RilValue {
      const st = tcpStreams.get(streamId as bigint);
      if (!st || st.closed) return $err(10n);
      try {
        st.socket.setNoDelay(Boolean(nodelay));
        const ka = Number(keepAliveMs);
        if (ka === 0) {
          st.socket.setKeepAlive(false);
        } else if (ka > 0) {
          st.socket.setKeepAlive(true, ka);
        }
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
      if (!st || st.closed || !st.readerOpen) return $err(10n);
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
          if (st.closed || !st.readerOpen) {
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
    netTcpReadBuf(
      rt: RilRuntime,
      streamId: RilValue,
      bufHandle: RilValue,
      offset: RilValue,
      count: RilValue,
    ): RilValue | AwaitSignal {
      const st = tcpStreams.get(streamId as bigint);
      if (!st || st.closed || !st.readerOpen) return $err(10n);
      const entry = rt.sysBufs.get(Number(bufHandle));
      if (!entry || !(entry.typed instanceof Uint8Array)) return $err(8n);
      const off = Number(offset);
      const cnt = Number(count);
      if (
        !Number.isFinite(off) ||
        !Number.isFinite(cnt) ||
        off < 0 ||
        cnt < 0 ||
        off + cnt > entry.len
      ) {
        return $err(8n);
      }
      if (cnt === 0) return $ok(0n);
      const dst = entry.typed;
      const copyOut = (chunk: Uint8Array): RilValue => {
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
      if (st.eof) return $ok(0n);
      const promise = new Promise<RilValue>((resolve) => {
        st.readWaiter = () => {
          if (st.closed || !st.readerOpen) {
            resolve($err(10n));
          } else if (st.chunks.length > 0) {
            resolve(copyOut(consumeTcpBytes(st, cnt)));
          } else if (st.errCode !== null) {
            const code = st.errCode;
            st.errCode = null;
            resolve($err(code));
          } else {
            resolve($ok(0n));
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
      if (!st || st.closed || !st.writerOpen) return $err(10n);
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
    netTcpWriteSlice(
      _rt: RilRuntime,
      streamId: RilValue,
      data: RilValue,
      offset: RilValue,
      count: RilValue,
    ): RilValue | AwaitSignal {
      const st = tcpStreams.get(streamId as bigint);
      if (!st || st.closed || !st.writerOpen) return $err(10n);
      const bytes = ($unwrapDraft(data) as RilBytes).b;
      const off = Number(offset);
      const cnt = Number(count);
      if (
        !Number.isFinite(off) ||
        !Number.isFinite(cnt) ||
        off < 0 ||
        cnt < 0 ||
        off + cnt > bytes.byteLength
      ) {
        return $err(8n);
      }
      if (cnt === 0) return $ok(0n);
      const sub = bytes.subarray(off, off + cnt);
      const promise = new Promise<RilValue>((resolve) => {
        try {
          st.socket.write(Buffer.from(sub.buffer, sub.byteOffset, sub.byteLength), (err) => {
            if (err) resolve($err(mapNetErr(err)));
            else resolve($ok(BigInt(sub.byteLength)));
          });
        } catch (e) {
          resolve($err(mapNetErr(e)));
        }
      });
      return { $rilAwait: true, promise };
    },
    netTcpSplit(_rt: RilRuntime, streamId: RilValue): RilValue {
      const st = tcpStreams.get(streamId as bigint);
      if (st && !st.closed && !st.split) {
        st.split = true;
        st.readerOpen = true;
        st.writerOpen = true;
      }
      return $UNIT;
    },
    netTcpReunite(_rt: RilRuntime, readerId: RilValue, writerId: RilValue): boolean {
      const rid = readerId as bigint;
      const wid = writerId as bigint;
      if (rid !== wid) return false;
      const st = tcpStreams.get(rid);
      if (!st || st.closed || !st.split || !st.readerOpen || !st.writerOpen) return false;
      st.split = false;
      return true;
    },
    netTcpShutdown(_rt: RilRuntime, streamId: RilValue, how: RilValue): RilValue {
      const st = tcpStreams.get(streamId as bigint);
      if (!st || st.closed) return $err(10n);
      const h = Number(how);
      try {
        if (h === 0) {
          if (!st.readerOpen) return $err(10n);
          st.eof = true;
          st.socket.pause();
          const w = st.readWaiter;
          st.readWaiter = null;
          if (w) w();
          return $ok($UNIT);
        }
        if (h === 1) {
          if (!st.writerOpen) return $err(10n);
          st.socket.end();
          return $ok($UNIT);
        }
        if (h === 2) {
          st.eof = true;
          st.socket.end();
          st.socket.pause();
          const w = st.readWaiter;
          st.readWaiter = null;
          if (w) w();
          return $ok($UNIT);
        }
        return $err(8n);
      } catch (e) {
        return $err(mapNetErr(e));
      }
    },
    netTcpClose(_rt: RilRuntime, streamId: RilValue): RilValue {
      const id = streamId as bigint;
      const st = tcpStreams.get(id);
      if (st) {
        st.closed = true;
        st.readerOpen = false;
        st.writerOpen = false;
        tcpStreams.delete(id);
        const w = st.readWaiter;
        st.readWaiter = null;
        st.socket.destroy();
        if (w) w();
      }
      return $UNIT;
    },
    netTcpCloseReader(_rt: RilRuntime, readerId: RilValue): RilValue {
      const id = readerId as bigint;
      const st = tcpStreams.get(id);
      if (st) {
        st.readerOpen = false;
        const w = st.readWaiter;
        st.readWaiter = null;
        if (w) w();
        if (!st.split || !st.writerOpen) {
          st.closed = true;
          tcpStreams.delete(id);
          st.socket.destroy();
        }
      }
      return $UNIT;
    },
    netTcpCloseWriter(_rt: RilRuntime, writerId: RilValue): RilValue {
      const id = writerId as bigint;
      const st = tcpStreams.get(id);
      if (st) {
        st.writerOpen = false;
        if (!st.split || !st.readerOpen) {
          st.closed = true;
          tcpStreams.delete(id);
          const w = st.readWaiter;
          st.readWaiter = null;
          st.socket.destroy();
          if (w) w();
        } else {
          try {
            st.socket.end();
          } catch {
            // ignore
          }
        }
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
    netTcpStreamLocalAddr(_rt: RilRuntime, streamId: RilValue): RilValue {
      const st = tcpStreams.get(streamId as bigint);
      if (!st || st.closed) return $err(10n);
      const addr = st.socket.localAddress;
      const port = st.socket.localPort;
      if (!addr || typeof port !== "number") return $err(9n);
      return $ok($mkTup([$mkStr(addr), BigInt(port)]));
    },
    netTcpStreamPeerAddr(_rt: RilRuntime, streamId: RilValue): RilValue {
      const st = tcpStreams.get(streamId as bigint);
      if (!st || st.closed) return $err(10n);
      const addr = st.socket.remoteAddress;
      const port = st.socket.remotePort;
      if (!addr || typeof port !== "number") return $err(9n);
      return $ok($mkTup([$mkStr(addr), BigInt(port)]));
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
        const s = net.createConnection({ path: sockPath, allowHalfOpen: true });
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
      const server = net.createServer({ allowHalfOpen: true });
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
      return adapter.netTcpRead!(rt, streamId, maxBytes);
    },
    netUnixWrite(rt: RilRuntime, streamId: RilValue, data: RilValue): RilValue | AwaitSignal {
      return adapter.netTcpWrite!(rt, streamId, data);
    },
    netUnixClose(rt: RilRuntime, streamId: RilValue): RilValue {
      return adapter.netTcpClose!(rt, streamId);
    },
    netUnixListenerClose(rt: RilRuntime, listenerId: RilValue): RilValue {
      return adapter.netTcpListenerClose!(rt, listenerId);
    },
  });
});
