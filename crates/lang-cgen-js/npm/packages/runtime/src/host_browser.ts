// @ril/runtime/browser — Browser / WebWorker / Electron Renderer host adapter.
// Compiled under tsconfig.core.json with zero @types/node dependency.

import { $UNIT, $unwrapDraft, type RilStr, type RilValue } from "./values.ts";
import type { RilHostAdapter, RilRuntime } from "./vm.ts";

interface BrowserGlobal {
  readonly performance?: { now(): number };
  readonly console?: { log(msg: string): void; error(msg: string): void };
}

const BROWSER_GLOBAL: BrowserGlobal = globalThis as unknown as BrowserGlobal;
const startPerf: number = BROWSER_GLOBAL.performance
  ? BROWSER_GLOBAL.performance.now()
  : Date.now();

export function createBrowserHost(): RilHostAdapter {
  let outBuf = "";
  let errBuf = "";
  const flushLines = (buf: string, sink: (line: string) => void): string => {
    const lines = buf.split("\n");
    for (let i = 0; i < lines.length - 1; i++) {
      sink(lines[i]!);
    }
    return lines[lines.length - 1] ?? "";
  };
  return {
    printRaw(text: string): void {
      outBuf = flushLines(outBuf + text, (l) => BROWSER_GLOBAL.console?.log(l));
    },
    eprintRaw(text: string): void {
      errBuf = flushLines(errBuf + text, (l) => BROWSER_GLOBAL.console?.error(l));
    },
    print(_rt: RilRuntime, v: RilValue): RilValue {
      outBuf = flushLines(outBuf + ($unwrapDraft(v) as RilStr).s, (l) =>
        BROWSER_GLOBAL.console?.log(l),
      );
      return $UNIT;
    },
    eprint(_rt: RilRuntime, v: RilValue): RilValue {
      errBuf = flushLines(errBuf + ($unwrapDraft(v) as RilStr).s, (l) =>
        BROWSER_GLOBAL.console?.error(l),
      );
      return $UNIT;
    },
    timeNowMs(): bigint {
      const now = BROWSER_GLOBAL.performance ? BROWSER_GLOBAL.performance.now() : Date.now();
      return BigInt(Math.max(0, Math.floor(now - startPerf)));
    },
    timeNowNs(): bigint {
      const now = BROWSER_GLOBAL.performance ? BROWSER_GLOBAL.performance.now() : Date.now();
      return BigInt(Math.max(0, Math.floor((now - startPerf) * 1_000_000)));
    },
  };
}
