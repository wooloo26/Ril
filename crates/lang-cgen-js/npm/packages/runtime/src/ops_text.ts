// @ril/runtime/ops_text — String, Bytes, UTF-8, Math, and Numeric radix runtime ops.

import {
  $codePoints,
  $decodeUtf8,
  $mkArr,
  $mkBytes,
  $mkStr,
  $NONE,
  $some,
  $unwrapDraft,
  type RilArray,
  type RilBytes,
  type RilStr,
  type RilSum,
  type RilValue,
} from "./values.ts";
import { type RilRuntime, registerOps } from "./vm_core.ts";

// @ril-section: STR_BYTES
// --- Helpers for String & Bytes runtime ops ---
const UNICODE_WS_START = /^[\t-\r \x85\xA0\u1680\u2000-\u200A\u2028\u2029\u202F\u205F\u3000]+/;
const UNICODE_WS_END = /[\t-\r \x85\xA0\u1680\u2000-\u200A\u2028\u2029\u202F\u205F\u3000]+$/;
const HEX_DIGITS = "0123456789abcdef";

function utf16ToScalarOffset(rs: RilStr, utf16Idx: number): number {
  const cps = $codePoints(rs);
  if (cps.length === rs.s.length) return utf16Idx;
  let scalars = 0;
  for (let i = 0; i < utf16Idx; ) {
    const code = rs.s.codePointAt(i)!;
    i += code > 0xffff ? 2 : 1;
    scalars++;
  }
  return scalars;
}

// @ril-end-section

// @ril-section: STR_BYTES
registerOps({
  concat(_rt: RilRuntime, a: RilValue, b: RilValue): RilStr {
    return $mkStr(($unwrapDraft(a) as RilStr).s + ($unwrapDraft(b) as RilStr).s);
  },
  concatMany(_rt: RilRuntime, arr: RilValue): RilStr {
    const a = $unwrapDraft(arr) as RilArray;
    return $mkStr(a.e.map((x) => ($unwrapDraft(x) as RilStr).s).join(""));
  },
  strStartsWith(_rt: RilRuntime, s: RilValue, p: RilValue): boolean {
    return ($unwrapDraft(s) as RilStr).s.startsWith(($unwrapDraft(p) as RilStr).s);
  },
  strEndsWith(_rt: RilRuntime, s: RilValue, p: RilValue): boolean {
    return ($unwrapDraft(s) as RilStr).s.endsWith(($unwrapDraft(p) as RilStr).s);
  },
  strContains(_rt: RilRuntime, s: RilValue, n: RilValue): boolean {
    return ($unwrapDraft(s) as RilStr).s.includes(($unwrapDraft(n) as RilStr).s);
  },
  strIndexOf(_rt: RilRuntime, s: RilValue, n: RilValue): RilSum {
    const rs = $unwrapDraft(s) as RilStr;
    const ns = ($unwrapDraft(n) as RilStr).s;
    const u = rs.s.indexOf(ns);
    if (u < 0) return $NONE;
    return $some(BigInt(utf16ToScalarOffset(rs, u)));
  },
  strLastIndexOf(_rt: RilRuntime, s: RilValue, n: RilValue): RilSum {
    const rs = $unwrapDraft(s) as RilStr;
    const ns = ($unwrapDraft(n) as RilStr).s;
    if (ns.length === 0) return $some(BigInt($codePoints(rs).length));
    const u = rs.s.lastIndexOf(ns);
    if (u < 0) return $NONE;
    return $some(BigInt(utf16ToScalarOffset(rs, u)));
  },
  strTrim(_rt: RilRuntime, s: RilValue): RilStr {
    const raw = ($unwrapDraft(s) as RilStr).s;
    const t = raw.replace(UNICODE_WS_START, "").replace(UNICODE_WS_END, "");
    return t.length === raw.length ? ($unwrapDraft(s) as RilStr) : $mkStr(t);
  },
  strTrimStart(_rt: RilRuntime, s: RilValue): RilStr {
    const raw = ($unwrapDraft(s) as RilStr).s;
    const t = raw.replace(UNICODE_WS_START, "");
    return t.length === raw.length ? ($unwrapDraft(s) as RilStr) : $mkStr(t);
  },
  strTrimEnd(_rt: RilRuntime, s: RilValue): RilStr {
    const raw = ($unwrapDraft(s) as RilStr).s;
    const t = raw.replace(UNICODE_WS_END, "");
    return t.length === raw.length ? ($unwrapDraft(s) as RilStr) : $mkStr(t);
  },
  strSplit(_rt: RilRuntime, s: RilValue, sep: RilValue): RilArray {
    const raw = ($unwrapDraft(s) as RilStr).s;
    const delim = ($unwrapDraft(sep) as RilStr).s;
    if (delim.length === 0) {
      const out: RilValue[] = [$mkStr("")];
      for (const ch of raw) out.push($mkStr(ch));
      out.push($mkStr(""));
      return $mkArr(out);
    }
    return $mkArr(raw.split(delim).map($mkStr));
  },
  strReplace(_rt: RilRuntime, s: RilValue, from: RilValue, to: RilValue): RilStr {
    const raw = ($unwrapDraft(s) as RilStr).s;
    const needle = ($unwrapDraft(from) as RilStr).s;
    const repl = ($unwrapDraft(to) as RilStr).s;
    if (needle.length === 0) {
      return $mkStr(["", ...Array.from(raw), ""].join(repl));
    }
    return $mkStr(raw.split(needle).join(repl));
  },
  strJoin(_rt: RilRuntime, arr: RilValue, sep: RilValue): RilStr {
    const a = $unwrapDraft(arr) as RilArray;
    const delim = ($unwrapDraft(sep) as RilStr).s;
    return $mkStr(a.e.map((x) => ($unwrapDraft(x) as RilStr).s).join(delim));
  },
  strRepeat(rt: RilRuntime, s: RilValue, count: RilValue): RilStr {
    const rs = $unwrapDraft(s) as RilStr;
    const n = Number(count);
    if (!Number.isSafeInteger(n) || n < 0) {
      rt.raise("String::repeat count out of range");
      return $mkStr("");
    }
    if (n === 0 || rs.s.length === 0) return $mkStr("");
    if (n === 1) return rs;
    return $mkStr(rs.s.repeat(n));
  },
  strToAsciiLower(_rt: RilRuntime, s: RilValue): RilStr {
    const raw = ($unwrapDraft(s) as RilStr).s;
    return $mkStr(raw.replace(/[A-Z]/g, (c) => c.toLowerCase()));
  },
  strToAsciiUpper(_rt: RilRuntime, s: RilValue): RilStr {
    const raw = ($unwrapDraft(s) as RilStr).s;
    return $mkStr(raw.replace(/[a-z]/g, (c) => c.toUpperCase()));
  },
  strScalars(_rt: RilRuntime, s: RilValue): RilArray {
    const cps = $codePoints($unwrapDraft(s) as RilStr);
    return $mkArr(cps.map((cp) => BigInt(cp)));
  },
  strFromScalars(_rt: RilRuntime, arr: RilValue): RilSum {
    const a = $unwrapDraft(arr) as RilArray;
    const parts: string[] = [];
    for (let i = 0; i < a.e.length; i++) {
      const cp = a.e[i];
      if (typeof cp !== "bigint" || cp < 0n || cp > 0x10ffffn || (cp >= 0xd800n && cp <= 0xdfffn)) {
        return $NONE;
      }
      parts.push(String.fromCodePoint(Number(cp)));
    }
    return $some($mkStr(parts.join("")));
  },
  strAt(rt: RilRuntime, s: RilValue, i: RilValue): bigint {
    const cps = $codePoints($unwrapDraft(s) as RilStr);
    const idx = Number(i);
    if (idx < 0 || idx >= cps.length) {
      rt.raise(`string scalar index ${idx} out of bounds (len ${cps.length})`);
      return 0n;
    }
    return BigInt(cps[idx]!);
  },
  bytesFromArray(_rt: RilRuntime, arr: RilValue): RilSum {
    const a = $unwrapDraft(arr) as RilArray;
    const out = new Uint8Array(a.e.length);
    for (let i = 0; i < a.e.length; i++) {
      const b = a.e[i];
      if (typeof b !== "bigint" || b < 0n || b > 255n) return $NONE;
      out[i] = Number(b);
    }
    return $some($mkBytes(out));
  },
  bytesConcatAll(_rt: RilRuntime, arr: RilValue): RilBytes {
    const a = $unwrapDraft(arr) as RilArray;
    let total = 0;
    for (let i = 0; i < a.e.length; i++) {
      total += ($unwrapDraft(a.e[i]!) as RilBytes).b.length;
    }
    const out = new Uint8Array(total);
    let pos = 0;
    for (let i = 0; i < a.e.length; i++) {
      const chunk = ($unwrapDraft(a.e[i]!) as RilBytes).b;
      out.set(chunk, pos);
      pos += chunk.length;
    }
    return $mkBytes(out);
  },
  bytesSliceUtf8(_rt: RilRuntime, data: RilValue, lo: RilValue, hi: RilValue): RilStr {
    const hay = ($unwrapDraft(data) as RilBytes).b;
    const start = Number(lo);
    const end = Number(hi);
    if (
      !Number.isSafeInteger(start) ||
      !Number.isSafeInteger(end) ||
      start < 0 ||
      start > end ||
      end > hay.length
    ) {
      return $mkStr("");
    }
    const decoded = $decodeUtf8($mkBytes(hay.subarray(start, end)));
    return decoded.f.length === 1 ? (decoded.f[0] as RilStr) : $mkStr("");
  },
  bytesToHex(_rt: RilRuntime, data: RilValue): RilStr {
    const raw = ($unwrapDraft(data) as RilBytes).b;
    let out = "";
    for (let i = 0; i < raw.length; i++) {
      const b = raw[i]!;
      out += HEX_DIGITS[b >> 4]! + HEX_DIGITS[b & 0xf]!;
    }
    return $mkStr(out);
  },
  bytesFromHex(_rt: RilRuntime, hex: RilValue): RilSum {
    const raw = ($unwrapDraft(hex) as RilStr).s;
    const out: number[] = [];
    let hi = -1;
    for (let i = 0; i < raw.length; i++) {
      const c = raw.charCodeAt(i);
      if (c === 0x20 || (c >= 0x09 && c <= 0x0d)) continue;
      let v = -1;
      if (c >= 0x30 && c <= 0x39) v = c - 0x30;
      else if (c >= 0x41 && c <= 0x46) v = c - 0x41 + 10;
      else if (c >= 0x61 && c <= 0x66) v = c - 0x61 + 10;
      else return $NONE;
      if (hi < 0) hi = v;
      else {
        out.push((hi << 4) | v);
        hi = -1;
      }
    }
    if (hi >= 0) return $NONE;
    return $some($mkBytes(new Uint8Array(out)));
  },
});
// @ril-end-section

// @ril-section: MATH_FMT
registerOps({
  parseIntRadix(rt: RilRuntime, text: RilValue, radix: RilValue): RilSum {
    const r = Number(radix);
    if (!Number.isSafeInteger(r) || r < 2 || r > 36) {
      rt.raise("Numeric::parse_int_radix invalid radix");
      return $NONE;
    }
    const raw = ($unwrapDraft(text) as RilStr).s;
    if (raw.length === 0) return $NONE;
    let idx = 0;
    let neg = false;
    const first = raw.charCodeAt(0);
    if (first === 0x2d) {
      neg = true;
      idx = 1;
    } else if (first === 0x2b) {
      idx = 1;
    }
    if (idx >= raw.length) return $NONE;
    let acc = 0n;
    while (idx < raw.length) {
      let chunk = 0;
      let mult = 1;
      const end = Math.min(raw.length, idx + 9);
      for (; idx < end; idx++) {
        const c = raw.charCodeAt(idx);
        let d = -1;
        if (c >= 0x30 && c <= 0x39) d = c - 0x30;
        else if (c >= 0x41 && c <= 0x5a) d = c - 0x41 + 10;
        else if (c >= 0x61 && c <= 0x7a) d = c - 0x61 + 10;
        if (d < 0 || d >= r) return $NONE;
        chunk = chunk * r + d;
        mult *= r;
      }
      acc = acc * BigInt(mult) + BigInt(chunk);
    }
    return $some(neg ? -acc : acc);
  },
  formatIntRadix(rt: RilRuntime, value: RilValue, radix: RilValue): RilStr {
    const r = Number(radix);
    if (!Number.isSafeInteger(r) || r < 2 || r > 36) {
      rt.raise("Numeric::format_int_radix invalid radix");
      return $mkStr("");
    }
    return $mkStr((value as bigint).toString(r));
  },

  trunc(rt: RilRuntime, x: number): bigint {
    if (!Number.isFinite(x)) {
      rt.raise("cannot convert non-finite f64 to int");
      return 0n;
    }
    return BigInt(Math.trunc(x));
  },
});
// @ril-end-section
