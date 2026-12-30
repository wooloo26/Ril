// @ril/runtime/ops_text — String, Bytes, UTF-8, Math, and Numeric radix runtime ops.

import {
  $codePoints,
  $decodeUtf8,
  $encodeUtf8,
  $isRilObj,
  $mkArr,
  $mkBytes,
  $mkStr,
  $NONE,
  $some,
  $UNIT,
  $unwrapDraft,
  K_ARR,
  K_BYTES,
  K_STR,
  K_VIEW,
  type RilArray,
  type RilBytes,
  type RilStr,
  type RilSum,
  type RilValue,
} from "./values.ts";
import { type RilRuntime, registerOps } from "./vm_core.ts";

// @ril-section: STR_BYTES
function extractBytes(arr: RilValue): Uint8Array | null {
  const raw = $unwrapDraft(arr);
  if ($isRilObj(raw) && raw.k === K_VIEW) {
    if (raw.kind === "bytes" && $isRilObj(raw.target)) {
      return (raw.target as RilBytes).b.slice(raw.off, raw.off + raw.len);
    }
    const out = new Uint8Array(raw.len);
    for (let i = 0; i < raw.len; i++) {
      const b = raw.get(raw.off + i);
      if (typeof b !== "bigint" || b < 0n || b > 255n) return null;
      out[i] = Number(b);
    }
    return out;
  }
  const a = raw as RilArray;
  const out = new Uint8Array(a.e.length);
  for (let i = 0; i < a.e.length; i++) {
    const b = a.e[i];
    if (typeof b !== "bigint" || b < 0n || b > 255n) return null;
    out[i] = Number(b);
  }
  return out;
}

function extractBytesRange(
  rt: RilRuntime,
  src: RilValue,
  off: number,
  count: number,
): Uint8Array | null {
  if (!Number.isSafeInteger(off) || !Number.isSafeInteger(count) || off < 0 || count < 0) {
    return null;
  }
  if (count === 0) return new Uint8Array(0);
  if (typeof src === "bigint" && rt.sysBufs) {
    const entry = rt.sysBufs.get(Number(src));
    if (!entry || !(entry.typed instanceof Uint8Array) || off + count > entry.typed.length) {
      return null;
    }
    return entry.typed.slice(off, off + count);
  }
  const raw = $unwrapDraft(src);
  if ($isRilObj(raw) && raw.k === K_BYTES) {
    if (off + count > raw.b.length) return null;
    return raw.b.slice(off, off + count);
  }
  if ($isRilObj(raw) && raw.k === K_VIEW) {
    if (off + count > raw.len) return null;
    if (raw.kind === "bytes" && $isRilObj(raw.target)) {
      const start = raw.off + off;
      return (raw.target as RilBytes).b.slice(start, start + count);
    }
    if (raw.kind === "sysbuf" && rt.sysBufs) {
      const entry = rt.sysBufs.get(Number(raw.target));
      if (!entry || !(entry.typed instanceof Uint8Array)) return null;
      const start = raw.off + off;
      return entry.typed.slice(start, start + count);
    }
    const out = new Uint8Array(count);
    for (let i = 0; i < count; i++) {
      const b = raw.get(raw.off + off + i);
      if (typeof b !== "bigint" || b < 0n || b > 255n) return null;
      out[i] = Number(b);
    }
    return out;
  }
  if ($isRilObj(raw) && raw.k === K_ARR) {
    if (off + count > raw.e.length) return null;
    const out = new Uint8Array(count);
    for (let i = 0; i < count; i++) {
      const b = raw.e[off + i];
      if (typeof b !== "bigint" || b < 0n || b > 255n) return null;
      out[i] = Number(b);
    }
    return out;
  }
  return null;
}
// @ril-end-section

// @ril-section: STR_BYTES | MATH_FMT
function copyBytesToSysDst(rt: RilRuntime, dst: RilValue, bytes: Uint8Array): bigint {
  const n = bytes.length;
  if (typeof dst === "bigint" && rt.sysBufs) {
    const entry = rt.sysBufs.get(Number(dst));
    if (!entry || !(entry.typed instanceof Uint8Array) || n > entry.typed.length) return -1n;
    entry.typed.set(bytes, 0);
    return BigInt(n);
  }
  const target = $unwrapDraft(dst);
  if ($isRilObj(target) && target.k === K_VIEW) {
    if (n > target.len) return -1n;
    if (target.kind === "sysbuf" && rt.sysBufs) {
      const entry = rt.sysBufs.get(Number(target.target));
      if (!entry || !(entry.typed instanceof Uint8Array)) return -1n;
      entry.typed.set(bytes, target.off);
      return BigInt(n);
    }
    for (let i = 0; i < n; i++) {
      target.set(target.off + i, BigInt(bytes[i]!));
    }
    return BigInt(n);
  }
  if ($isRilObj(target) && target.k === K_ARR) {
    if (n > target.e.length) return -1n;
    for (let i = 0; i < n; i++) {
      target.e[i] = BigInt(bytes[i]!);
    }
    return BigInt(n);
  }
  return -1n;
}

// @ril-end-section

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
    const out = extractBytes(arr);
    return out ? $some($mkBytes(out)) : $NONE;
  },
  bytesFromU8(rt: RilRuntime, arr: RilValue): RilBytes {
    const out = extractBytes(arr);
    if (!out) {
      rt.raise("Bytes::from_u8 requires U8 values");
      return $mkBytes(new Uint8Array(0));
    }
    return $mkBytes(out);
  },
  bytesCopySlice(
    rt: RilRuntime,
    dst: RilValue,
    dstOff: RilValue,
    src: RilValue,
    srcOff: RilValue,
    count: RilValue,
  ): RilValue {
    const doff = Number(dstOff);
    const soff = Number(srcOff);
    const cnt = Number(count);
    if (
      !Number.isSafeInteger(doff) ||
      !Number.isSafeInteger(soff) ||
      !Number.isSafeInteger(cnt) ||
      doff < 0 ||
      soff < 0 ||
      cnt < 0
    ) {
      rt.raise("Bytes::copy_slice offset or count out of bounds");
      return $UNIT;
    }
    if (cnt === 0) return $UNIT;
    const bytes = extractBytesRange(rt, src, soff, cnt);
    if (!bytes) {
      rt.raise("Bytes::copy_slice source range out of bounds");
      return $UNIT;
    }
    if (typeof dst === "bigint" && rt.sysBufs) {
      const entry = rt.sysBufs.get(Number(dst));
      if (!entry || !(entry.typed instanceof Uint8Array) || doff + cnt > entry.typed.length) {
        rt.raise("Bytes::copy_slice destination range out of bounds");
        return $UNIT;
      }
      entry.typed.set(bytes, doff);
      return $UNIT;
    }
    const target = $unwrapDraft(dst);
    if ($isRilObj(target) && target.k === K_VIEW) {
      if (doff + cnt > target.len) {
        rt.raise("Bytes::copy_slice destination range out of bounds");
        return $UNIT;
      }
      if (target.kind === "sysbuf" && rt.sysBufs) {
        const entry = rt.sysBufs.get(Number(target.target));
        if (!entry || !(entry.typed instanceof Uint8Array)) {
          rt.raise("Bytes::copy_slice destination range out of bounds");
          return $UNIT;
        }
        entry.typed.set(bytes, target.off + doff);
        return $UNIT;
      }
      for (let i = 0; i < cnt; i++) {
        target.set(target.off + doff + i, BigInt(bytes[i]!));
      }
      return $UNIT;
    }
    if ($isRilObj(target) && target.k === K_ARR) {
      if (doff + cnt > target.e.length) {
        rt.raise("Bytes::copy_slice destination range out of bounds");
        return $UNIT;
      }
      for (let i = 0; i < cnt; i++) {
        target.e[doff + i] = BigInt(bytes[i]!);
      }
      return $UNIT;
    }
    rt.raise("Bytes::copy_slice destination is not a mutable byte slice");
    return $UNIT;
  },
  bytesFromSlice(rt: RilRuntime, src: RilValue, offset: RilValue, count: RilValue): RilBytes {
    const bytes = extractBytesRange(rt, src, Number(offset), Number(count));
    if (!bytes) {
      rt.raise("Bytes::from_slice range out of bounds");
      return $mkBytes(new Uint8Array(0));
    }
    return $mkBytes(bytes);
  },
  bytesExtendSlice(
    rt: RilRuntime,
    dst: RilValue,
    src: RilValue,
    offset: RilValue,
    count: RilValue,
  ): RilValue {
    const cnt = Number(count);
    if (cnt === 0) return $UNIT;
    const bytes = extractBytesRange(rt, src, Number(offset), cnt);
    if (!bytes) {
      rt.raise("Bytes::extend_slice source range out of bounds");
      return $UNIT;
    }
    const target = $unwrapDraft(dst);
    if (!$isRilObj(target) || target.k !== K_ARR) {
      rt.raise("cannot resize a non-array byte buffer");
      return $UNIT;
    }
    for (let i = 0; i < bytes.length; i++) {
      target.e.push(BigInt(bytes[i]!));
    }
    return $UNIT;
  },
  bytesExtendStr(rt: RilRuntime, dst: RilValue, text: RilValue): RilValue {
    const raw = $unwrapDraft(text);
    if (!$isRilObj(raw) || raw.k !== K_STR) {
      rt.raise("expected str");
      return $UNIT;
    }
    const target = $unwrapDraft(dst);
    if (!$isRilObj(target) || target.k !== K_ARR) {
      rt.raise("cannot resize a non-array byte buffer");
      return $UNIT;
    }
    const bytes = $encodeUtf8(raw).b;
    for (let i = 0; i < bytes.length; i++) {
      target.e.push(BigInt(bytes[i]!));
    }
    return $UNIT;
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
  sysStrCopyBytes(rt: RilRuntime, dst: RilValue, text: RilValue): bigint {
    return copyBytesToSysDst(rt, dst, $encodeUtf8(text).b);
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
  sysFormatF64(rt: RilRuntime, dst: RilValue, x: number): bigint {
    let text: string;
    if (Number.isNaN(x)) text = "NaN";
    else if (x === Number.POSITIVE_INFINITY) text = "inf";
    else if (x === Number.NEGATIVE_INFINITY) text = "-inf";
    else if (Object.is(x, -0)) text = "-0";
    else text = String(x);
    const bytes = new Uint8Array(text.length);
    for (let i = 0; i < text.length; i++) bytes[i] = text.charCodeAt(i);
    return copyBytesToSysDst(rt, dst, bytes);
  },
  sysFormatF32(rt: RilRuntime, dst: RilValue, x: number): bigint {
    const f = Math.fround(x);
    let text: string;
    if (Number.isNaN(f)) text = "NaN";
    else if (f === Number.POSITIVE_INFINITY) text = "inf";
    else if (f === Number.NEGATIVE_INFINITY) text = "-inf";
    else if (Object.is(f, -0)) text = "-0";
    else text = String(f);
    const bytes = new Uint8Array(text.length);
    for (let i = 0; i < text.length; i++) bytes[i] = text.charCodeAt(i);
    return copyBytesToSysDst(rt, dst, bytes);
  },
});
// @ril-end-section
