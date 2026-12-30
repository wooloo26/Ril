// @ril/runtime/host_node_core — Node.js core host adapter (stdio, monotonic time, extender registry).

import fs from "node:fs";
import {
  $err,
  $mkBytes,
  $mkStr,
  $mkTup,
  $NONE,
  $ok,
  $some,
  $UNIT,
  $unwrapDraft,
  type RilStr,
  type RilValue,
} from "./values.ts";
import type { AwaitSignal, RilHostAdapter, RilRuntime } from "./vm_core.ts";

export type NodeHostExtender = (adapter: RilHostAdapter) => void;

// @ril-section: STDIO | OS_HOST
export function errMsg(e: unknown): string {
  return e instanceof Error ? e.message : String(e);
}

// @ril-end-section

// @ril-section: STDIO
function ioErr(e: unknown): RilValue {
  const code = (e as NodeJS.ErrnoException | undefined)?.code;
  let tag = 99n;
  if (code === "EPIPE") tag = 1n;
  else if (code === "EINTR") tag = 2n;
  else if (code === "EINVAL") tag = 3n;
  else if (code === "EACCES" || code === "EPERM") tag = 4n;
  else if (code === "ENOSYS" || code === "EOPNOTSUPP") tag = 5n;
  return $err($mkTup([tag, $mkStr(errMsg(e))]));
}

// @ril-end-section

const NODE_HOST_EXTENDERS: NodeHostExtender[] = [];

export function registerNodeHostExtender(ext: NodeHostExtender): void {
  NODE_HOST_EXTENDERS.push(ext);
}

export function createNodeHost(): RilHostAdapter {
  // @ril-section: TIME
  const startHr: bigint = process.hrtime.bigint();
  // @ril-end-section

  const adapter: RilHostAdapter = {
    printRaw(text: string): void {
      process.stdout.write(text);
    },
    eprintRaw(text: string): void {
      process.stderr.write(text);
    },
    // @ril-section: STDIO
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
        return ioErr(e);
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
        return ioErr(e);
      }
    },
    readStdinExact(_rt: RilRuntime, count: RilValue): RilValue {
      const n = Number(count);
      if (n < 0) return $err($mkTup([3n, $mkStr("negative byte count")]));
      try {
        const buf = Buffer.alloc(n);
        let off = 0;
        while (off < n) {
          const r = fs.readSync(0, buf, off, n - off, null);
          if (r === 0) return $err($mkTup([0n, $mkStr("unexpected EOF")]));
          off += r;
        }
        return $ok($mkBytes(new Uint8Array(buf)));
      } catch (e) {
        return ioErr(e);
      }
    },
    // @ril-end-section
    // @ril-section: TIME
    timeNowMs(): bigint {
      return (process.hrtime.bigint() - startHr) / 1_000_000n;
    },
    timeNowNs(): bigint {
      return process.hrtime.bigint() - startHr;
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
      if (dur <= 0) return $UNIT;
      let timer: ReturnType<typeof setTimeout> | null = null;
      const promise = new Promise<void>((resolve) => {
        timer = setTimeout(() => {
          timer = null;
          resolve();
        }, dur);
      });
      return {
        $rilAwait: true,
        promise,
        onResolve: (): RilValue => $UNIT,
        cancel: (): void => {
          if (timer !== null) {
            clearTimeout(timer);
            timer = null;
          }
        },
      };
    },
    // @ril-end-section

    testIndex(): bigint {
      const raw = process.env["__TEST_INDEX"];
      return raw ? BigInt(Number.parseInt(raw, 10) || 0) : 0n;
    },
  };

  for (const ext of NODE_HOST_EXTENDERS) {
    ext(adapter);
  }
  return adapter;
}
