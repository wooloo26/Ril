// @ril/runtime/browser — Browser / WebWorker / Electron Renderer host adapter.
// Compiled under tsconfig.core.json with zero @types/node dependency.
import { $err, $UNIT, $unwrapDraft } from "./values.js";
const BROWSER_GLOBAL = globalThis;
// @ril-section: TIME
const startPerf = BROWSER_GLOBAL.performance
    ? BROWSER_GLOBAL.performance.now()
    : Date.now();
// @ril-end-section
export function createBrowserHost() {
    let outBuf = "";
    let errBuf = "";
    const flushLines = (buf, sink) => {
        const lines = buf.split("\n");
        for (let i = 0; i < lines.length - 1; i++) {
            sink(lines[i]);
        }
        return lines[lines.length - 1] ?? "";
    };
    return {
        printRaw(text) {
            outBuf = flushLines(outBuf + text, (l) => BROWSER_GLOBAL.console?.log(l));
        },
        eprintRaw(text) {
            errBuf = flushLines(errBuf + text, (l) => BROWSER_GLOBAL.console?.error(l));
        },
        // @ril-section: STDIO
        print(_rt, v) {
            outBuf = flushLines(outBuf + $unwrapDraft(v).s, (l) => BROWSER_GLOBAL.console?.log(l));
            return $UNIT;
        },
        eprint(_rt, v) {
            errBuf = flushLines(errBuf + $unwrapDraft(v).s, (l) => BROWSER_GLOBAL.console?.error(l));
            return $UNIT;
        },
        // @ril-end-section
        // @ril-section: TIME
        timeNowMs() {
            const now = BROWSER_GLOBAL.performance ? BROWSER_GLOBAL.performance.now() : Date.now();
            return BigInt(Math.max(0, Math.floor(now - startPerf)));
        },
        timeNowNs() {
            const now = BROWSER_GLOBAL.performance ? BROWSER_GLOBAL.performance.now() : Date.now();
            return BigInt(Math.max(0, Math.floor((now - startPerf) * 1_000_000)));
        },
        timeUnixMs() {
            return BigInt(Date.now());
        },
        timeUnixNs() {
            const ns = BigInt(Date.now()) * 1000000n;
            if (ns > 9223372036854775807n)
                return 9223372036854775807n;
            if (ns < -9223372036854775808n)
                return -9223372036854775808n;
            return ns;
        },
        timeLocalOffsetSec(_rt, unixSeconds) {
            const ms = Number(unixSeconds) * 1000;
            const d = new Date(ms);
            if (Number.isNaN(d.getTime()))
                return -2147483648n;
            const off = -d.getTimezoneOffset() * 60;
            return off >= -86400 && off <= 86400 ? BigInt(off) : -2147483648n;
        },
        timeSleepMs(_rt, ms) {
            const dur = Number(ms);
            if (dur <= 0 || !BROWSER_GLOBAL.setTimeout)
                return $UNIT;
            let timer = null;
            const promise = new Promise((resolve) => {
                timer = BROWSER_GLOBAL.setTimeout(() => {
                    timer = null;
                    resolve();
                }, dur);
            });
            return {
                $rilAwait: true,
                promise,
                onResolve: () => $UNIT,
                cancel: () => {
                    if (timer !== null && BROWSER_GLOBAL.clearTimeout) {
                        BROWSER_GLOBAL.clearTimeout(timer);
                        timer = null;
                    }
                },
            };
        },
        // @ril-end-section
        // @ril-section: NET
        netDnsResolve() {
            return $err(13n);
        },
        netTcpConnect() {
            return $err(13n);
        },
        netTcpListen() {
            return $err(13n);
        },
        netTcpListenOpts() {
            return $err(13n);
        },
        netTcpSetOptions() {
            return $err(13n);
        },
        netTcpAccept() {
            return $err(13n);
        },
        netTcpRead() {
            return $err(13n);
        },
        netTcpReadBuf() {
            return $err(13n);
        },
        netTcpWrite() {
            return $err(13n);
        },
        netTcpWriteSlice() {
            return $err(13n);
        },
        netTcpSplit() {
            return $UNIT;
        },
        netTcpReunite() {
            return false;
        },
        netTcpShutdown() {
            return $err(13n);
        },
        netTcpClose() {
            return $UNIT;
        },
        netTcpCloseReader() {
            return $UNIT;
        },
        netTcpCloseWriter() {
            return $UNIT;
        },
        netTcpListenerClose() {
            return $UNIT;
        },
        netTcpLocalAddr() {
            return $err(13n);
        },
        netTcpStreamLocalAddr() {
            return $err(13n);
        },
        netTcpStreamPeerAddr() {
            return $err(13n);
        },
        netUdpBind() {
            return $err(13n);
        },
        netUdpSendTo() {
            return $err(13n);
        },
        netUdpRecvFrom() {
            return $err(13n);
        },
        netUdpClose() {
            return $UNIT;
        },
        netUdpLocalAddr() {
            return $err(13n);
        },
        netUnixConnect() {
            return $err(13n);
        },
        netUnixListen() {
            return $err(13n);
        },
        netUnixAccept() {
            return $err(13n);
        },
        netUnixRead() {
            return $err(13n);
        },
        netUnixWrite() {
            return $err(13n);
        },
        netUnixClose() {
            return $UNIT;
        },
        netUnixListenerClose() {
            return $UNIT;
        },
        // @ril-end-section
    };
}
