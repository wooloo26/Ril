// @ril/runtime/host_node_core — Node.js core host adapter (stdio, monotonic time, extender registry).
import fs from "node:fs";
import { $err, $mkBytes, $mkStr, $NONE, $ok, $some, $UNIT, $unwrapDraft, } from "./values.js";
// @ril-section: STDIO | OS_HOST
export function errMsg(e) {
    return e instanceof Error ? e.message : String(e);
}
// @ril-end-section
const NODE_HOST_EXTENDERS = [];
export function registerNodeHostExtender(ext) {
    NODE_HOST_EXTENDERS.push(ext);
}
export function createNodeHost() {
    // @ril-section: TIME
    const startHr = process.hrtime.bigint();
    // @ril-end-section
    const adapter = {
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
        testIndex() {
            const raw = process.env["__TEST_INDEX"];
            return raw ? BigInt(Number.parseInt(raw, 10) || 0) : 0n;
        },
    };
    for (const ext of NODE_HOST_EXTENDERS) {
        ext(adapter);
    }
    return adapter;
}
