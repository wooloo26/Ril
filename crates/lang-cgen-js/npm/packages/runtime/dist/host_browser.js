// @ril/runtime/browser — Browser / WebWorker / Electron Renderer host adapter.
// Compiled under tsconfig.core.json with zero @types/node dependency.
import { $UNIT, $unwrapDraft } from "./values.js";
const BROWSER_GLOBAL = globalThis;
const startPerf = BROWSER_GLOBAL.performance
    ? BROWSER_GLOBAL.performance.now()
    : Date.now();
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
        print(_rt, v) {
            outBuf = flushLines(outBuf + $unwrapDraft(v).s, (l) => BROWSER_GLOBAL.console?.log(l));
            return $UNIT;
        },
        eprint(_rt, v) {
            errBuf = flushLines(errBuf + $unwrapDraft(v).s, (l) => BROWSER_GLOBAL.console?.error(l));
            return $UNIT;
        },
        timeNowMs() {
            const now = BROWSER_GLOBAL.performance ? BROWSER_GLOBAL.performance.now() : Date.now();
            return BigInt(Math.max(0, Math.floor(now - startPerf)));
        },
        timeNowNs() {
            const now = BROWSER_GLOBAL.performance ? BROWSER_GLOBAL.performance.now() : Date.now();
            return BigInt(Math.max(0, Math.floor((now - startPerf) * 1_000_000)));
        },
    };
}
//# sourceMappingURL=host_browser.js.map
