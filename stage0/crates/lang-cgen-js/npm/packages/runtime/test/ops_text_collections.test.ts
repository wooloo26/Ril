import assert from "node:assert/strict";
import { describe, it } from "node:test";
import {
  $decodeUtf8,
  $encodeUtf8,
  $mathRound,
  $mkArr,
  $mkBytes,
  $mkMap,
  $mkStr,
  $mkTup,
  $NONE,
  $parseF64,
  type RilArray,
  type RilBytes,
  type RilStr,
  type RilSum,
} from "../src/values.ts";
import { $ops, createRuntime } from "../src/vm.ts";

describe("@ril/runtime text, math & collection ops", () => {
  it("handles Unicode scalar strings, UTF-8, hex & numeric radix parsing", () => {
    const rt = createRuntime();
    assert.equal($ops.len(rt, $mkStr("😀a")), 2n);
    assert.equal(($ops.strIndexOf(rt, $mkStr("😀a😀b"), $mkStr("b")) as RilSum).f[0], 3n);
    assert.equal(($ops.strLastIndexOf(rt, $mkStr("😀a😀b"), $mkStr("😀")) as RilSum).f[0], 2n);
    assert.equal($ops.strTrim(rt, $mkStr("\u0085 ok \u3000")).s, "ok");
    assert.equal($ops.strReplace(rt, $mkStr("😀a"), $mkStr(""), $mkStr("-")).s, "-😀-a-");
    assert.equal($ops.strToAsciiLower(rt, $mkStr("AbC-İ")).s, "abc-İ");

    const encoded = $encodeUtf8($mkStr("hi😀"));
    assert.equal((($decodeUtf8(encoded) as RilSum).f[0] as RilStr).s, "hi😀");
    assert.equal($decodeUtf8($mkBytes(new Uint8Array([0xff, 0xfe]))), $NONE);

    const valid = $ops.bytesFromArray(rt, $mkArr([65n, 66n]));
    assert.equal($ops.isTagId(rt, valid, 1n), true);
    const invalid = $ops.bytesFromArray(rt, $mkArr([256n]));
    assert.equal($ops.isTagId(rt, invalid, 0n), true);
    const fromU8 = $ops.bytesFromU8(rt, $mkArr([72n, 105n]));
    assert.deepEqual(Array.from(fromU8.b), [72, 105]);
    const view = $ops.sliceViewFromBytes(rt, $mkBytes(new Uint8Array([65, 66, 67])));
    assert.deepEqual(Array.from($ops.bytesFromU8(rt, view).b), [65, 66, 67]);
    assert.equal($ops.isTagId(rt, $ops.bytesFromArray(rt, view), 1n), true);
    assert.equal($ops.bytesToHex(rt, $mkBytes(new Uint8Array([0x48, 0x69]))).s, "4869");
    assert.deepEqual(
      Array.from((($ops.bytesFromHex(rt, $mkStr("4869")) as RilSum).f[0] as RilBytes).b),
      [0x48, 0x69],
    );

    assert.equal($mathRound(2.5), 3);
    assert.equal($mathRound(-2.5), -3);
    assert.equal(($parseF64($mkStr("3.5")) as RilSum).f[0], 3.5);
    assert.equal(($ops.parseIntRadix(rt, $mkStr("deadbeef"), 16n) as RilSum).f[0], 0xdeadbeefn);
    assert.equal($ops.parseIntRadix(rt, $mkStr("1_000"), 10n), $NONE);
    assert.equal($ops.formatIntRadix(rt, -255n, 16n).s, "-ff");
    assert.equal($ops.trunc(rt, -2.9).f[0], -2n);
    assert.equal($ops.trunc(rt, Number.POSITIVE_INFINITY), $NONE);
    assert.equal($ops.trunc(rt, Number.NaN), $NONE);
  });

  it("supports array sort (NaN last), slice, splitView/commit & structural Maps", () => {
    const rt = createRuntime();
    const floats = $mkArr([2.0, Number.NaN, -1.0]);
    $ops.arraySort(rt, floats);
    assert.equal(floats.e[0], -1.0);
    assert.equal(floats.e[1], 2.0);
    assert.equal(Number.isNaN(floats.e[2]), true);

    const sub = $ops.slice(rt, $mkArr([10n, 20n, 30n, 40n]), 1n, 3n, false, false) as RilArray;
    assert.deepEqual(sub.e, [20n, 30n]);

    const base = $mkArr([1n, 2n, 3n, 4n]);
    const view = $ops.arraySplitView(rt, base, 1n, 2n) as RilArray;
    view.e[0] = 99n;
    $ops.arraySplitCommit(rt, base, view, 1n);
    assert.deepEqual(base.e, [1n, 99n, 3n, 4n]);

    const m = $mkMap([]);
    assert.equal($ops.mapReplace(rt, m, $mkTup([1n, 2n]), $mkStr("v1")), $NONE);
    assert.equal($ops.mapContains(rt, m, $mkTup([1n, 2n])), true);
    assert.equal(($ops.load(rt, m, $mkTup([1n, 2n])) as RilStr).s, "v1");
    assert.equal($ops.safeLoad(rt, m, $mkTup([9n, 9n])), $NONE);
    assert.equal((($ops.mapRemove(rt, m, $mkTup([1n, 2n])) as RilSum).f[0] as RilStr).s, "v1");
    assert.equal($ops.mapPopEntry(rt, m), $NONE);
  });
});
