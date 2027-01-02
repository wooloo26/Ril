import assert from "node:assert/strict";
import { existsSync, mkdtempSync, readdirSync, readFileSync, rmSync } from "node:fs";
import os from "node:os";
import path from "node:path";
import { describe, it } from "node:test";
import { fileURLToPath } from "node:url";
import { createBrowserHost } from "../src/host_browser.ts";
import { createNodeHost } from "../src/host_node.ts";
import {
  $mkArr,
  $mkBytes,
  $mkStr,
  $some,
  type RilBytes,
  type RilStr,
  type RilSum,
  type RilTuple,
} from "../src/values.ts";
import { $ops, type AwaitSignal, createRuntime } from "../src/vm.ts";

const EXPECTED_RUNTIME_MODULES = [
  "devtools.js",
  "ffi.js",
  "host_browser.js",
  "host_node_core.js",
  "host_node_net.js",
  "host_node_os.js",
  "ops_collections.js",
  "ops_conc.js",
  "ops_sys.js",
  "ops_text.js",
  "values.js",
  "vm_core.js",
];

describe("@ril/runtime browser & node host adapters and runtime/ sync", () => {
  it("browser host provides monotonic clocks and rejects host networking", () => {
    const host = createBrowserHost();
    const rt = createRuntime({ host });
    assert.ok(host.timeNowMs!(rt) >= 0n);
    assert.ok(host.timeNowNs!(rt) >= 0n);
    const dnsRes = host.netDnsResolve!(rt, $mkStr("localhost")) as RilSum;
    assert.equal($ops.isTagId(rt, dnsRes, 3n), true);
  });

  it("node host provides isolated instances, monotonic clocks, fs, symlink & env", () => {
    const host1 = createNodeHost();
    const host2 = createNodeHost();
    assert.notEqual(host1, host2);

    const rt = createRuntime({ host: host1 });
    assert.ok(host1.timeNowNs!(rt) >= 0n);
    assert.equal($ops.isTagId(rt, host1.envCurrentDir!(rt), 2n), true);

    const dir = mkdtempSync(path.join(os.tmpdir(), "ril-js-host-test-"));
    try {
      const fpath = path.join(dir, "sample.bin");
      assert.equal(
        $ops.isTagId(
          rt,
          host1.fsWriteBytes!(rt, $mkStr(fpath), $mkBytes(new Uint8Array([1, 2, 3]))),
          2n,
        ),
        true,
      );
      const readRes = host1.fsReadBytes!(rt, $mkStr(fpath)) as RilSum;
      assert.equal($ops.isTagId(rt, readRes, 2n), true);
      assert.deepEqual(Array.from((readRes.f[0] as RilBytes).b), [1, 2, 3]);
      assert.equal($ops.isTagId(rt, host1.fsSync!(rt, $mkStr(fpath)), 2n), true);

      const link = path.join(dir, "link.bin");
      if (host1.fsSymlink && host1.fsReadLink) {
        const sres = host1.fsSymlink(rt, $mkStr(fpath), $mkStr(link));
        if ($ops.isTagId(rt, sres, 2n)) {
          const lres = host1.fsReadLink(rt, $mkStr(link)) as RilSum;
          assert.equal((lres.f[0] as RilStr).s, fpath);
        }
      }

      // Subprocess spawnSync via node -e
      const procRes = host1.procRun!(
        rt,
        $mkStr(process.execPath),
        $mkArr([$mkStr("-e"), $mkStr("process.stdout.write('ok')")]),
        $ops.$NONE,
        $ops.$mkMap([]),
        false,
        $mkBytes(new Uint8Array()),
        $ops.$NONE,
      );
      assert.equal($ops.isTagId(rt, procRes, 2n), true);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });

  it("consumes child handles on kill, timeout, and cancelled wait", async () => {
    const host = createNodeHost();
    const rt = createRuntime({ host });
    function spawnSleeper(): bigint {
      const result = host.procSpawn!(
        rt,
        $mkStr(process.execPath),
        $mkArr([$mkStr("-e"), $mkStr("setTimeout(() => {}, 5000)")]),
        $ops.$NONE,
        $ops.$mkMap([]),
        false,
        $mkBytes(new Uint8Array()),
      ) as RilSum;
      assert.equal(result.tag, 2);
      return result.f[0] as bigint;
    }

    const killed = spawnSleeper();
    assert.equal((host.procKill!(rt, killed) as RilSum).tag, 2);
    assert.equal((host.procTryWait!(rt, killed) as RilSum).tag, 3);

    const cancelled = spawnSleeper();
    const wait = host.procWait!(rt, cancelled, $ops.$NONE) as AwaitSignal;
    wait.cancel!();
    assert.equal((host.procTryWait!(rt, cancelled) as RilSum).tag, 3);

    const timed = spawnSleeper();
    const limited = host.procWait!(rt, timed, $some(10n)) as AwaitSignal;
    const result = limited.onResolve!(await limited.promise) as RilSum;
    assert.equal(result.tag, 2);
    assert.equal((result.f[0] as RilTuple).f[2], true);
    assert.equal((host.procTryWait!(rt, timed) as RilSum).tag, 3);
  });

  it("keeps crates/lang-cgen-js/runtime/*.js synced with compiled dist/ with zero stale files", () => {
    const testDir = path.dirname(fileURLToPath(import.meta.url));
    const runtimePkgDir = path.resolve(testDir, "..");
    const distDir = path.join(runtimePkgDir, "dist");
    if (!existsSync(distDir)) return;
    const outRuntimeDir = path.resolve(runtimePkgDir, "..", "..", "..", "runtime");

    const actualFiles = readdirSync(outRuntimeDir)
      .filter((f) => f.endsWith(".js"))
      .sort();
    assert.deepEqual(actualFiles, EXPECTED_RUNTIME_MODULES);

    for (const file of EXPECTED_RUNTIME_MODULES) {
      const distPath = path.join(distDir, file);
      const body = readFileSync(distPath, "utf8")
        .replace(/\r\n/g, "\n")
        .replace(/\n?\/\/# sourceMappingURL=[^\n]*\n?$/u, "")
        .trimEnd();
      const expected = `${body}\n`;
      const actual = readFileSync(path.join(outRuntimeDir, file), "utf8");
      assert.equal(actual, expected, `runtime/${file} is out of sync with dist/${file}`);
    }
  });
});
