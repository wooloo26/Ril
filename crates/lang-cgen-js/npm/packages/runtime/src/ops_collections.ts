// @ril/runtime/ops_collections — Array, Map, Record, Tuple, Sum, Slice, and Sort runtime ops.

import {
  $cmp,
  $codePoints,
  $draftChild,
  $draftInsert,
  $eq,
  $isRilObj,
  $mkArr,
  $mkBytes,
  $mkRec,
  $mkStr,
  $mkSum,
  $mkTup,
  $mkView,
  $NONE,
  $some,
  $UNIT,
  $unwrapDraft,
  K_ARR,
  K_BYTES,
  K_MAP,
  K_REC,
  K_STR,
  K_SUM,
  K_TUP,
  K_VIEW,
  type RilArray,
  type RilBytes,
  type RilMap,
  type RilRecord,
  type RilSliceView,
  type RilStr,
  type RilSum,
  type RilValue,
} from "./values.ts";
import { $ops, chargeArenaArrayPush, type RilRuntime, registerOps } from "./vm_core.ts";

registerOps({
  len(rt: RilRuntime, val: RilValue): bigint {
    const v = $unwrapDraft(val);
    if (!$isRilObj(v)) {
      rt.raise("len expects collection, str, or bytes");
      return 0n;
    }
    switch (v.k) {
      case K_STR:
        return BigInt($codePoints(v).length);
      case K_BYTES:
        return BigInt(v.b.length);
      case K_ARR:
        return BigInt(v.e.length);
      case K_VIEW:
        return BigInt(v.len);
      case K_TUP:
        return BigInt(v.f.length);
      case K_MAP:
        return BigInt(v.e.length);
      default:
        rt.raise("unsupported len target");
        return 0n;
    }
  },

  arrayGet(rt: RilRuntime, arr: RilValue, idx: RilValue): RilValue {
    const a = $unwrapDraft(arr);
    const i = Number(idx);
    if ($isRilObj(a) && a.k === K_VIEW) {
      if (i < 0 || i >= a.len) {
        rt.raise(`array index ${i} out of bounds (len ${a.len})`);
        return $UNIT;
      }
      return a.get(a.off + i);
    }
    const ar = a as RilArray;
    if (i < 0 || i >= ar.e.length) {
      rt.raise(`array index ${i} out of bounds (len ${ar.e.length})`);
      return $UNIT;
    }
    return $draftChild(rt, arr, i, ar.e[i]!);
  },
  arraySet(rt: RilRuntime, arr: RilValue, idx: RilValue, val: RilValue): RilValue {
    const a = $unwrapDraft(arr);
    const i = Number(idx);
    if ($isRilObj(a) && a.k === K_VIEW) {
      if (i < 0 || i >= a.len) {
        rt.raise(`array index ${i} out of bounds (len ${a.len})`);
        return $UNIT;
      }
      a.set(a.off + i, val);
      return $UNIT;
    }
    const ar = a as RilArray;
    if (i < 0 || i >= ar.e.length) {
      rt.raise(`array index ${i} out of bounds (len ${ar.e.length})`);
      return $UNIT;
    }
    ar.e[i] = $draftInsert(rt, arr, val);
    return $UNIT;
  },
  arrayPush(rt: RilRuntime, arr: RilValue, val: RilValue): RilValue {
    const a = $unwrapDraft(arr) as RilArray;
    if (!chargeArenaArrayPush(rt, a)) {
      return $UNIT;
    }
    a.e.push($draftInsert(rt, arr, val));
    return $UNIT;
  },
  arrayPop(_rt: RilRuntime, arr: RilValue): RilSum {
    const a = $unwrapDraft(arr) as RilArray;
    return a.e.length === 0 ? $NONE : $some(a.e.pop()!);
  },
  arrayTruncate(rt: RilRuntime, arr: RilValue, newLen: RilValue): RilValue {
    const a = $unwrapDraft(arr);
    if ($isRilObj(a) && a.k === K_VIEW) {
      rt.raise("cannot resize a fixed split slice view");
      return $UNIT;
    }
    const ar = a as RilArray;
    const limit = Number(newLen);
    if (limit >= 0 && limit < ar.e.length) {
      ar.e.length = limit;
    }
    return $UNIT;
  },
  arraySwap(rt: RilRuntime, arr: RilValue, i: RilValue, j: RilValue): RilValue {
    const a = $unwrapDraft(arr);
    const ia = Number(i);
    const ib = Number(j);
    if ($isRilObj(a) && a.k === K_VIEW) {
      if (ia < 0 || ia >= a.len || ib < 0 || ib >= a.len) {
        rt.raise("array swap index out of bounds");
        return $UNIT;
      }
      const tmp = a.get(a.off + ia);
      a.set(a.off + ia, a.get(a.off + ib));
      a.set(a.off + ib, tmp);
      return $UNIT;
    }
    const ar = a as RilArray;
    if (ia < 0 || ia >= ar.e.length || ib < 0 || ib >= ar.e.length) {
      rt.raise("array swap index out of bounds");
      return $UNIT;
    }
    const tmp = ar.e[ia]!;
    ar.e[ia] = ar.e[ib]!;
    ar.e[ib] = tmp;
    return $UNIT;
  },
  arrayReverse(_rt: RilRuntime, arr: RilValue): RilValue {
    const a = $unwrapDraft(arr);
    if ($isRilObj(a) && a.k === K_VIEW) {
      for (let lo = 0, hi = a.len - 1; lo < hi; lo++, hi--) {
        const tmp = a.get(a.off + lo);
        a.set(a.off + lo, a.get(a.off + hi));
        a.set(a.off + hi, tmp);
      }
      return $UNIT;
    }
    (a as RilArray).e.reverse();
    return $UNIT;
  },
  arraySort(rt: RilRuntime, arr: RilValue): RilValue {
    const a = $unwrapDraft(arr);
    const cmpFn = (x: RilValue, y: RilValue): number => {
      if (typeof x === "number" && typeof y === "number") {
        const xn = Number.isNaN(x);
        const yn = Number.isNaN(y);
        if (xn && yn) return 0;
        if (xn) return 1;
        if (yn) return -1;
        return x < y ? -1 : x > y ? 1 : 0;
      }
      const c = $cmp(rt, x, y);
      return Number.isNaN(c) ? 0 : c;
    };
    if ($isRilObj(a) && a.k === K_VIEW) {
      if (a.len <= 1) return $UNIT;
      const tmp: RilValue[] = new Array<RilValue>(a.len);
      for (let idx = 0; idx < a.len; idx++) tmp[idx] = a.get(a.off + idx);
      tmp.sort(cmpFn);
      for (let idx = 0; idx < a.len; idx++) a.set(a.off + idx, tmp[idx]!);
      return $UNIT;
    }
    const ar = a as RilArray;
    if (ar.e.length <= 1) return $UNIT;
    ar.e.sort(cmpFn);
    return $UNIT;
  },
  recordGet(rt: RilRuntime, rec: RilValue, idx: RilValue): RilValue {
    const r = $unwrapDraft(rec) as RilRecord;
    const i = Number(idx);
    return $draftChild(rt, rec, i, r.f[i]!);
  },
  recordSet(rt: RilRuntime, rec: RilValue, idx: RilValue, val: RilValue): RilValue {
    const r = $unwrapDraft(rec) as RilRecord;
    r.f[Number(idx)] = $draftInsert(rt, rec, val);
    return $UNIT;
  },
  mapReplace(rt: RilRuntime, m: RilValue, k: RilValue, v: RilValue): RilSum {
    const map = $unwrapDraft(m) as RilMap;
    const ins = $draftInsert(rt, m, v);
    for (const entry of map.e) {
      if ($eq(rt, entry[0], k)) {
        const old = entry[1];
        entry[1] = ins;
        return $some(old);
      }
    }
    map.e.push([k, ins]);
    return $NONE;
  },
  mapRemove(rt: RilRuntime, m: RilValue, k: RilValue): RilSum {
    const map = $unwrapDraft(m) as RilMap;
    const idx = map.e.findIndex(([k2]) => $eq(rt, k2, k));
    if (idx < 0) return $NONE;
    const removed = map.e.splice(idx, 1)[0];
    return removed ? $some(removed[1]) : $NONE;
  },
  mapPopEntry(_rt: RilRuntime, m: RilValue): RilSum {
    const map = $unwrapDraft(m) as RilMap;
    const popped = map.e.pop();
    if (!popped) return $NONE;
    return $some($mkTup([popped[0], popped[1]]));
  },
  mapContains(rt: RilRuntime, m: RilValue, k: RilValue): boolean {
    const map = $unwrapDraft(m) as RilMap;
    return map.e.some(([k2]) => $eq(rt, k2, k));
  },
  mapKeys(_rt: RilRuntime, m: RilValue): RilArray {
    const map = $unwrapDraft(m) as RilMap;
    return $mkArr(map.e.map(([k]) => k));
  },
  mapEntries(_rt: RilRuntime, m: RilValue): RilArray {
    const map = $unwrapDraft(m) as RilMap;
    return $mkArr(map.e.map(([k, v]) => $mkTup([k, v])));
  },
  mapKeyAt(rt: RilRuntime, m: RilValue, pos: RilValue): RilValue {
    const map = $unwrapDraft(m) as RilMap;
    const i = Number(pos);
    if (i < 0 || i >= map.e.length) {
      rt.raise("map key index out of bounds");
      return $UNIT;
    }
    return map.e[i]![0];
  },
  iterAt(rt: RilRuntime, col: RilValue, pos: RilValue): RilValue {
    const c = $unwrapDraft(col);
    if ($isRilObj(c) && c.k === K_MAP) {
      const i = Number(pos);
      if (i < 0 || i >= c.e.length) {
        rt.raise("map iter index out of bounds");
        return $UNIT;
      }
      const [k, v] = c.e[i]!;
      return $mkTup([k, $draftChild(rt, col, k, v)]);
    }
    return $ops.load(rt, col, pos);
  },
  load(rt: RilRuntime, target: RilValue, key: RilValue): RilValue {
    const t = $unwrapDraft(target);
    if (!$isRilObj(t)) {
      rt.raise("cannot load from non-object");
      return $UNIT;
    }
    switch (t.k) {
      case K_ARR:
      case K_VIEW:
        return $ops.arrayGet(rt, target, key);
      case K_TUP:
      case K_SUM:
        return $draftChild(rt, target, Number(key), t.f[Number(key)]!);
      case K_REC: {
        if (typeof key === "bigint" || typeof key === "number") {
          return $ops.recordGet(rt, target, key);
        }
        const kname = ($unwrapDraft(key) as RilStr).s;
        const shape = rt.recordShapes[t.shape] ?? [];
        const idx = shape.findIndex(([n]) => n === kname);
        if (idx < 0) {
          rt.raise(`missing record field '${kname}'`);
          return $UNIT;
        }
        return $draftChild(rt, target, idx, t.f[idx]!);
      }
      case K_MAP: {
        for (const entry of t.e) {
          if ($eq(rt, entry[0], key)) return $draftChild(rt, target, entry[0], entry[1]);
        }
        rt.raise("map key not found");
        return $UNIT;
      }
      case K_STR: {
        const cps = $codePoints(t);
        const i = Number(key);
        if (i < 0 || i >= cps.length) {
          rt.raise("string index out of bounds");
          return $UNIT;
        }
        return $mkStr(String.fromCodePoint(cps[i]!));
      }
      case K_BYTES: {
        const i = Number(key);
        if (i < 0 || i >= t.b.length) {
          rt.raise("bytes index out of bounds");
          return $UNIT;
        }
        return BigInt(t.b[i]!);
      }
      default:
        rt.raise("unsupported load target");
        return $UNIT;
    }
  },
  store(rt: RilRuntime, target: RilValue, key: RilValue, val: RilValue): RilValue {
    const t = $unwrapDraft(target);
    if (!$isRilObj(t)) {
      rt.raise("unsupported store target");
      return $UNIT;
    }
    const ins = $draftInsert(rt, target, val);
    switch (t.k) {
      case K_ARR:
      case K_VIEW:
        return $ops.arraySet(rt, target, key, ins);
      case K_TUP:
      case K_SUM:
        t.f[Number(key)] = ins;
        return $UNIT;
      case K_REC: {
        if (typeof key === "bigint" || typeof key === "number") {
          t.f[Number(key)] = ins;
          return $UNIT;
        }
        const kname = ($unwrapDraft(key) as RilStr).s;
        const shape = rt.recordShapes[t.shape] ?? [];
        const idx = shape.findIndex(([n]) => n === kname);
        if (idx >= 0) t.f[idx] = ins;
        return $UNIT;
      }
      case K_MAP:
        $ops.mapReplace(rt, target, key, ins);
        return $UNIT;
      default:
        rt.raise("unsupported store target");
        return $UNIT;
    }
  },
  safeLoad(rt: RilRuntime, target: RilValue, key: RilValue): RilSum {
    const t = $unwrapDraft(target);
    if (!$isRilObj(t)) return $NONE;
    switch (t.k) {
      case K_ARR: {
        const i = Number(key);
        return i >= 0 && i < t.e.length ? $some($draftChild(rt, target, i, t.e[i]!)) : $NONE;
      }
      case K_VIEW: {
        const i = Number(key);
        return i >= 0 && i < t.len ? $some(t.get(t.off + i)) : $NONE;
      }
      case K_MAP: {
        for (const entry of t.e) {
          if ($eq(rt, entry[0], key)) return $some($draftChild(rt, target, entry[0], entry[1]));
        }
        return $NONE;
      }
      case K_STR: {
        const cps = $codePoints(t);
        const i = Number(key);
        return i >= 0 && i < cps.length ? $some($mkStr(String.fromCodePoint(cps[i]!))) : $NONE;
      }
      case K_BYTES: {
        const i = Number(key);
        return i >= 0 && i < t.b.length ? $some(BigInt(t.b[i]!)) : $NONE;
      }
      default:
        return $NONE;
    }
  },
  safeMember(rt: RilRuntime, opt: RilValue, key: RilValue): RilSum {
    const o = $unwrapDraft(opt);
    if (!$isRilObj(o) || o.k !== K_SUM || o.tag === 0 || o.f.length === 0) return $NONE;
    return $some($ops.load(rt, o.f[0]!, key));
  },
  slice(
    rt: RilRuntime,
    target: RilValue,
    start: RilValue,
    end: RilValue,
    inclusive: boolean,
    safe: boolean,
  ): RilValue {
    const t = $unwrapDraft(target);
    if (!$isRilObj(t) || (t.k !== K_STR && t.k !== K_BYTES && t.k !== K_ARR && t.k !== K_VIEW)) {
      if (safe) return $NONE;
      rt.raise("unsupported slice target");
      return $UNIT;
    }
    const len =
      t.k === K_STR
        ? $codePoints(t).length
        : t.k === K_BYTES
          ? t.b.length
          : t.k === K_VIEW
            ? t.len
            : t.e.length;
    const s = start === $UNIT ? 0 : Number(start);
    let e = end === $UNIT ? len : Number(end);
    if (inclusive && end !== $UNIT) e += 1;
    if (s < 0 || e < s || e > len) {
      if (safe) return $NONE;
      rt.raise(`slice ${s}..${e} out of bounds for length ${len}`);
      return $UNIT;
    }
    let out: RilValue;
    if (t.k === K_STR) {
      out = $mkStr(String.fromCodePoint(...$codePoints(t).slice(s, e)));
    } else if (t.k === K_BYTES) {
      out = $mkBytes(t.b.slice(s, e));
    } else if (t.k === K_VIEW) {
      const elems: RilValue[] = new Array<RilValue>(e - s);
      for (let i = 0; i < e - s; i++) elems[i] = t.get(t.off + s + i);
      out = $mkArr(elems);
    } else {
      out = $mkArr(t.e.slice(s, e));
    }
    return safe ? $some(out) : out;
  },

  tupleNew(_rt: RilRuntime, len: RilValue): RilValue {
    return $mkTup(new Array<RilValue>(Number(len)).fill($UNIT));
  },
  recordNew(_rt: RilRuntime, shape: RilValue, len: RilValue): RilValue {
    return $mkRec(Number(shape), new Array<RilValue>(Number(len)).fill($UNIT));
  },
  tagNNew(_rt: RilRuntime, tagId: RilValue, len: RilValue): RilValue {
    return $mkSum(Number(tagId), new Array<RilValue>(Number(len)).fill($UNIT));
  },

  arraySplitView(_rt: RilRuntime, arr: RilValue, offset: RilValue, len: RilValue): RilValue {
    const a = $unwrapDraft(arr);
    const o = Math.max(0, Number(offset));
    const l = Math.max(0, Number(len));
    if ($isRilObj(a) && a.k === K_VIEW) {
      const clampedOff = Math.min(o, a.len);
      const clampedLen = Math.min(l, a.len - clampedOff);
      return $mkView(a.kind, a.target, a.off + clampedOff, clampedLen, a.get, a.set);
    }
    if (!$isRilObj(a) || a.k !== K_ARR) return arr;
    return $mkArr(a.e.slice(o, o + l));
  },
  arraySplitCommit(_rt: RilRuntime, arr: RilValue, view: RilValue, offset: RilValue): RilValue {
    const a = $unwrapDraft(arr);
    const v = $unwrapDraft(view);
    if ($isRilObj(a) && a.k === K_VIEW) return $UNIT;
    if (!$isRilObj(a) || a.k !== K_ARR || !$isRilObj(v) || v.k !== K_ARR) return $UNIT;
    const o = Math.max(0, Number(offset));
    for (let i = 0; i < v.e.length && o + i < a.e.length; i++) {
      a.e[o + i] = v.e[i]!;
    }
    return $UNIT;
  },
  sliceViewFromBytes(_rt: RilRuntime, bytesVal: RilValue): RilValue {
    const b = $unwrapDraft(bytesVal);
    if (!$isRilObj(b) || b.k !== K_BYTES) return bytesVal;
    const raw = (b as RilBytes).b;
    const view: RilSliceView = $mkView(
      "bytes",
      b,
      0,
      raw.length,
      (idx) => BigInt(raw[idx]!),
      () => {},
    );
    return view;
  },
});
