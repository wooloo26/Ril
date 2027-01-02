// @ril/runtime/browser — Browser / WebWorker / Electron Renderer host adapter.
// Compiled under tsconfig.core.json with zero @types/node dependency.

import { $err, $UNIT, $unwrapDraft, type RilStr, type RilValue } from "./values.ts";
import type { AwaitSignal, RilHostAdapter, RilRuntime } from "./vm_core.ts";

interface BrowserGlobal {
  readonly performance?: { now(): number };
  readonly console?: { log(msg: string): void; error(msg: string): void };
  readonly setTimeout?: (fn: () => void, ms: number) => unknown;
  readonly clearTimeout?: (id: unknown) => void;
}

const BROWSER_GLOBAL: BrowserGlobal = globalThis as unknown as BrowserGlobal;
// @ril-section: TIME
const startPerf: number = BROWSER_GLOBAL.performance
  ? BROWSER_GLOBAL.performance.now()
  : Date.now();

// @ril-end-section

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
    // @ril-section: STDIO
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
    // @ril-end-section
    // @ril-section: TIME
    timeNowMs(): bigint {
      const now = BROWSER_GLOBAL.performance ? BROWSER_GLOBAL.performance.now() : Date.now();
      return BigInt(Math.max(0, Math.floor(now - startPerf)));
    },
    timeNowNs(): bigint {
      const now = BROWSER_GLOBAL.performance ? BROWSER_GLOBAL.performance.now() : Date.now();
      return BigInt(Math.max(0, Math.floor((now - startPerf) * 1_000_000)));
    },
    timeUnixMs(): bigint {
      return BigInt(Date.now());
    },
    timeUnixNs(): bigint {
      const ns = BigInt(Date.now()) * 1_000_000n;
      if (ns > 9223372036854775807n) return 9223372036854775807n;
      if (ns < -9223372036854775808n) return -9223372036854775808n;
      return ns;
    },
    timeLocalOffsetSec(_rt: RilRuntime, unixSeconds: RilValue): bigint {
      const ms = Number(unixSeconds as bigint) * 1000;
      const d = new Date(ms);
      if (Number.isNaN(d.getTime())) return -2147483648n;
      const off = -d.getTimezoneOffset() * 60;
      return off >= -86400 && off <= 86400 ? BigInt(off) : -2147483648n;
    },
    timeSleepMs(_rt: RilRuntime, ms: RilValue): RilValue | AwaitSignal {
      const dur = Number(ms);
      if (dur <= 0 || !BROWSER_GLOBAL.setTimeout) return $UNIT;
      let timer: unknown = null;
      const promise = new Promise<void>((resolve) => {
        timer = BROWSER_GLOBAL.setTimeout!(() => {
          timer = null;
          resolve();
        }, dur);
      });
      return {
        $rilAwait: true,
        promise,
        onResolve: (): RilValue => $UNIT,
        cancel: (): void => {
          if (timer !== null && BROWSER_GLOBAL.clearTimeout) {
            BROWSER_GLOBAL.clearTimeout(timer);
            timer = null;
          }
        },
      };
    },
    // @ril-end-section
    // @ril-section: NET
    netDnsResolve(): RilValue {
      return $err(13n);
    },
    netTcpConnect(): RilValue {
      return $err(13n);
    },
    netTcpListen(): RilValue {
      return $err(13n);
    },
    netTcpListenOpts(): RilValue {
      return $err(13n);
    },
    netTcpSetOptions(): RilValue {
      return $err(13n);
    },
    netTcpAccept(): RilValue {
      return $err(13n);
    },
    netTcpRead(): RilValue {
      return $err(13n);
    },
    netTcpReadBuf(): RilValue {
      return $err(13n);
    },
    netTcpWrite(): RilValue {
      return $err(13n);
    },
    netTcpWriteSlice(): RilValue {
      return $err(13n);
    },
    netTcpSplit(): RilValue {
      return $UNIT;
    },
    netTcpReunite(): boolean {
      return false;
    },
    netTcpShutdown(): RilValue {
      return $err(13n);
    },
    netTcpClose(): RilValue {
      return $UNIT;
    },
    netTcpCloseReader(): RilValue {
      return $UNIT;
    },
    netTcpCloseWriter(): RilValue {
      return $UNIT;
    },
    netTcpListenerClose(): RilValue {
      return $UNIT;
    },
    netTcpLocalAddr(): RilValue {
      return $err(13n);
    },
    netTcpStreamLocalAddr(): RilValue {
      return $err(13n);
    },
    netTcpStreamPeerAddr(): RilValue {
      return $err(13n);
    },
    netUdpBind(): RilValue {
      return $err(13n);
    },
    netUdpSendTo(): RilValue {
      return $err(13n);
    },
    netUdpRecvFrom(): RilValue {
      return $err(13n);
    },
    netUdpClose(): RilValue {
      return $UNIT;
    },
    netUdpLocalAddr(): RilValue {
      return $err(13n);
    },
    netUnixConnect(): RilValue {
      return $err(13n);
    },
    netUnixListen(): RilValue {
      return $err(13n);
    },
    netUnixAccept(): RilValue {
      return $err(13n);
    },
    netUnixRead(): RilValue {
      return $err(13n);
    },
    netUnixWrite(): RilValue {
      return $err(13n);
    },
    netUnixClose(): RilValue {
      return $UNIT;
    },
    netUnixListenerClose(): RilValue {
      return $UNIT;
    },
    // @ril-end-section
  };
}
