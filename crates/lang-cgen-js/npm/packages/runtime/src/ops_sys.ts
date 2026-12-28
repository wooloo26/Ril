// @ril/runtime/ops_sys — Arena, Sys::Buffer, Atomics, Par/Sync, and CSPRNG runtime ops.

import {
  $clone,
  $eq,
  $isRilObj,
  $mkArr,
  $mkRec,
  $mkSum,
  $mkTup,
  $mkView,
  $UNIT,
  $unwrapDraft,
  K_ARR,
  K_VIEW,
  type RilArray,
  type RilRecord,
  type RilValue,
} from "./values.ts";
import {
  $ops,
  type AwaitSignal,
  getConcHooks,
  type JsArena,
  type RilRuntime,
  type RilSysBufEntry,
  registerArenaChargeHook,
  registerOps,
  type TypedArrayView,
  UNWIND_NONE,
  UNWIND_OOM,
} from "./vm_core.ts";

// @ril-section: ARENA
const ARENA_OWNER_MAP = new WeakMap<object, { arena: JsArena; elemSize: number }>();

function packedElemSize(kind: number): number {
  switch (kind) {
    case 3:
    case 4:
      return 1;
    case 5:
    case 6:
      return 2;
    case 7:
    case 8:
    case 9:
      return 4;
    default:
      return 8;
  }
}

function chargeArena(rt: RilRuntime, arena: JsArena | null, bytes: number): boolean {
  if (!arena) return true;
  const aligned = (bytes + 7) & ~7;
  const next = arena.used + aligned;
  if (arena.fixed && next > arena.cap) {
    rt.unwindState = UNWIND_OOM;
    return false;
  }
  arena.used = next;
  if (!arena.fixed && arena.used > arena.cap) {
    arena.cap = Math.max(arena.cap * 2, arena.used);
  }
  return true;
}

// @ril-end-section

// @ril-section: ARENA
registerArenaChargeHook((rt: RilRuntime, arr: RilArray): boolean => {
  const owned = ARENA_OWNER_MAP.get(arr);
  if (owned && !chargeArena(rt, owned.arena, owned.elemSize)) {
    return false;
  }
  return true;
});

registerOps({
  sysArenaNew(rt: RilRuntime, cap: RilValue): bigint {
    const n = Number(cap);
    if (!Number.isFinite(n) || n <= 0) return 0n;
    const id = rt.nextArenaId++;
    rt.arenas.set(id, { id, cap: Math.max(64, n), used: 0, fixed: false });
    return BigInt(id);
  },
  sysArenaUsed(rt: RilRuntime, handle: RilValue): bigint {
    const a = rt.arenas.get(Number(handle));
    return a ? BigInt(a.used) : 0n;
  },
  sysArenaCap(rt: RilRuntime, handle: RilValue): bigint {
    const a = rt.arenas.get(Number(handle));
    return a ? BigInt(a.cap) : 0n;
  },
  sysArenaFree(rt: RilRuntime, handle: RilValue): RilValue {
    rt.arenas.delete(Number(handle));
    return $UNIT;
  },
  arenaScopeEnter(rt: RilRuntime, handle: RilValue): bigint {
    const arena = rt.arenas.get(Number(handle));
    if (!arena) {
      rt.unwindState = UNWIND_OOM;
      return 0n;
    }
    const fid = rt.nextArenaId++;
    rt.arenaFrames.set(fid, {
      prevActive: rt.activeArena,
      arena,
      savedUsed: arena.used,
      freeOnAbort: false,
    });
    rt.activeArena = arena;
    return BigInt(fid);
  },
  arenaFixedEnter(rt: RilRuntime, backing: RilValue): bigint {
    const b = $unwrapDraft(backing);
    const cap = $isRilObj(b) ? (b.k === K_ARR ? b.e.length : b.k === K_VIEW ? b.len : 0) : 0;
    const id = rt.nextArenaId++;
    const arena: JsArena = { id, cap, used: 0, fixed: true };
    rt.arenas.set(id, arena);
    const fid = rt.nextArenaId++;
    rt.arenaFrames.set(fid, {
      prevActive: rt.activeArena,
      arena,
      savedUsed: 0,
      freeOnAbort: true,
    });
    rt.activeArena = arena;
    return BigInt(fid);
  },
  arenaScopedEnter(rt: RilRuntime, cap: RilValue): bigint {
    const n = Number(cap);
    if (!Number.isFinite(n) || n <= 0) {
      rt.unwindState = UNWIND_OOM;
      return 0n;
    }
    const id = rt.nextArenaId++;
    const arena: JsArena = { id, cap: Math.max(64, n), used: 0, fixed: false };
    rt.arenas.set(id, arena);
    const fid = rt.nextArenaId++;
    rt.arenaFrames.set(fid, {
      prevActive: rt.activeArena,
      arena,
      savedUsed: 0,
      freeOnAbort: true,
    });
    rt.activeArena = arena;
    return BigInt(fid);
  },
  arenaScopeAbort(rt: RilRuntime, token: RilValue): RilValue {
    const fid = Number(token);
    const frame = rt.arenaFrames.get(fid);
    if (frame) {
      rt.arenaFrames.delete(fid);
      rt.activeArena = frame.prevActive;
      frame.arena.used = frame.savedUsed;
      if (frame.freeOnAbort) {
        rt.arenas.delete(frame.arena.id);
      }
    }
    return $UNIT;
  },
  arenaScopeExit(rt: RilRuntime, token: RilValue, retVal: RilValue): RilValue {
    $ops.arenaScopeAbort(rt, token);
    return retVal;
  },
  arenaCurrent(rt: RilRuntime): bigint {
    return rt.activeArena ? BigInt(rt.activeArena.id) : 0n;
  },
  arenaInRegionEnter(rt: RilRuntime, token: RilValue): bigint {
    const prev = rt.activeArena ? BigInt(rt.activeArena.id) : 0n;
    const id = Number(token);
    rt.activeArena = id === 0 ? null : (rt.arenas.get(id) ?? null);
    return prev;
  },
  arenaInRegionExit(rt: RilRuntime, savedPrev: RilValue): RilValue {
    const id = Number(savedPrev);
    rt.activeArena = id === 0 ? null : (rt.arenas.get(id) ?? null);
    return $UNIT;
  },
  arenaTakeOom(rt: RilRuntime): boolean {
    if (rt.unwindState === UNWIND_OOM) {
      rt.unwindState = UNWIND_NONE;
      return true;
    }
    return false;
  },
  arenaArrayNew(rt: RilRuntime, cap: RilValue, elemSize: number): RilValue {
    const n = Math.max(0, Number(cap));
    if (!chargeArena(rt, rt.activeArena, 40 + n * elemSize)) {
      return $UNIT;
    }
    const arr = $mkArr([]);
    if (rt.activeArena) {
      ARENA_OWNER_MAP.set(arr, { arena: rt.activeArena, elemSize });
    }
    return arr;
  },
  arenaRawArrayNew(rt: RilRuntime, elemKind: RilValue, cap: RilValue): RilValue {
    return $ops.arenaArrayNew(rt, cap, packedElemSize(Number(elemKind)));
  },
  arenaRecordNew(rt: RilRuntime, shape: RilValue, len: RilValue): RilValue {
    const n = Math.max(0, Number(len));
    if (!chargeArena(rt, rt.activeArena, 24 + n * 8)) {
      return $UNIT;
    }
    return $mkRec(Number(shape), new Array<RilValue>(n).fill($UNIT));
  },
  arenaTupleNew(rt: RilRuntime, len: RilValue): RilValue {
    const n = Math.max(0, Number(len));
    if (!chargeArena(rt, rt.activeArena, 24 + n * 8)) {
      return $UNIT;
    }
    return $mkTup(new Array<RilValue>(n).fill($UNIT));
  },
  arenaTagNew(rt: RilRuntime, tagId: RilValue, len: RilValue): RilValue {
    const n = Math.max(0, Number(len));
    if (n > 0 && !chargeArena(rt, rt.activeArena, 24 + n * 8)) {
      return $UNIT;
    }
    return $mkSum(Number(tagId), new Array<RilValue>(n).fill($UNIT));
  },
});
// @ril-end-section

// @ril-section: SYS_BUF
function mkSysBufTypedArray(
  elemSize: number,
  elemKind: number,
  len: number,
): TypedArrayView | null {
  if (elemKind === 6 && elemSize === 4) return new Float32Array(len);
  if (elemKind === 2 && elemSize === 8) return new Float64Array(len);
  if (elemKind === 4 && elemSize === 8) return new BigUint64Array(len);
  if (elemKind === 5 && elemSize === 8) return new BigInt64Array(len);
  if (elemKind === 0) {
    if (elemSize === 1) return new Uint8Array(len);
    if (elemSize === 2) return new Uint16Array(len);
    if (elemSize === 4) return new Uint32Array(len);
  }
  if (elemKind === 1) {
    if (elemSize === 1) return new Int8Array(len);
    if (elemSize === 2) return new Int16Array(len);
    if (elemSize === 4) return new Int32Array(len);
  }
  return null;
}

function fillSysBufTyped(view: TypedArrayView, val: RilValue, start: number, end: number): void {
  if (start >= end) return;
  if (view instanceof BigUint64Array) {
    view.fill(BigInt.asUintN(64, BigInt(val as bigint | number)), start, end);
  } else if (view instanceof BigInt64Array) {
    view.fill(BigInt.asIntN(64, BigInt(val as bigint | number)), start, end);
  } else {
    view.fill(Number(val), start, end);
  }
}
// @ril-end-section

// @ril-section: SYS_BUF
registerOps({
  sysBufAlloc(
    rt: RilRuntime,
    count: RilValue,
    init: RilValue,
    elemSize: RilValue,
    elemKind: RilValue,
  ): bigint {
    const len = Number(count);
    const es = Number(elemSize);
    const ek = Number(elemKind);
    if (!Number.isSafeInteger(len) || len < 0 || es <= 0 || ek < 0 || ek > 6) return 0n;
    const typed = mkSysBufTypedArray(es, ek, len);
    let entry: RilSysBufEntry;
    if (typed !== null) {
      fillSysBufTyped(typed, init, 0, len);
      entry = { elemSize: es, elemKind: ek, len, typed, values: null, recordWords: 0 };
    } else if (ek === 3) {
      const rw = Math.floor(es / 8);
      if (rw <= 0) return 0n;
      const rec = $unwrapDraft(init) as RilRecord;
      const vals = new Array<RilValue>(len * rw);
      for (let i = 0; i < len; i++) {
        for (let w = 0; w < rw; w++) {
          vals[i * rw + w] = rec.f[w]!;
        }
      }
      entry = { elemSize: es, elemKind: ek, len, typed: null, values: vals, recordWords: rw };
    } else {
      const vals = new Array<RilValue>(len).fill(init);
      entry = { elemSize: es, elemKind: ek, len, typed: null, values: vals, recordWords: 0 };
    }
    const id = rt.nextSyncId++;
    rt.sysBufs.set(id, entry);
    return BigInt(id);
  },
  sysBufAllocF64(rt: RilRuntime, count: RilValue, init: RilValue): bigint {
    return $ops.sysBufAlloc(rt, count, init, 8n, 2n);
  },
  sysBufFree(rt: RilRuntime, handle: RilValue): RilValue {
    const id = Number(handle);
    const e = rt.sysBufs.get(id);
    if (e && !e.external) {
      rt.sysBufs.delete(id);
    }
    return $UNIT;
  },
  sysBufLen(rt: RilRuntime, handle: RilValue): bigint {
    const e = rt.sysBufs.get(Number(handle));
    return BigInt(e ? e.len : 0);
  },
  sliceViewFromSysBuf(rt: RilRuntime, handle: RilValue): RilValue {
    const e = rt.sysBufs.get(Number(handle));
    const len = e ? e.len : 0;
    return $mkView(
      "sysbuf",
      handle,
      0,
      len,
      (idx) => $ops.sysBufGet(rt, handle, BigInt(idx)),
      (idx, val) => {
        $ops.sysBufSet(rt, handle, BigInt(idx), val);
      },
    );
  },
  sysBufGet(rt: RilRuntime, handle: RilValue, idx: RilValue): RilValue {
    const e = rt.sysBufs.get(Number(handle));
    const i = Number(idx);
    if (!e || i < 0 || i >= e.len) return $UNIT;
    if (e.typed !== null) {
      if (e.typed instanceof Float32Array || e.typed instanceof Float64Array) {
        return e.typed[i]!;
      }
      if (e.typed instanceof BigUint64Array || e.typed instanceof BigInt64Array) {
        return e.typed[i]!;
      }
      return BigInt(e.typed[i]!);
    }
    return e.values![i]!;
  },
  sysBufSet(rt: RilRuntime, handle: RilValue, idx: RilValue, val: RilValue): RilValue {
    const e = rt.sysBufs.get(Number(handle));
    const i = Number(idx);
    if (!e || i < 0 || i >= e.len) return $UNIT;
    if (e.typed !== null) {
      if (e.typed instanceof BigUint64Array) {
        e.typed[i] = BigInt.asUintN(64, BigInt(val as bigint | number));
      } else if (e.typed instanceof BigInt64Array) {
        e.typed[i] = BigInt.asIntN(64, BigInt(val as bigint | number));
      } else {
        e.typed[i] = Number(val);
      }
    } else if (e.elemKind === 3 && e.values !== null) {
      const rec = $unwrapDraft(val) as RilRecord;
      const base = i * e.recordWords;
      for (let w = 0; w < e.recordWords; w++) e.values[base + w] = rec.f[w]!;
    } else if (e.values !== null) {
      e.values[i] = val;
    }
    return $UNIT;
  },
  sysBufGetF64(rt: RilRuntime, handle: RilValue, idx: RilValue): number {
    const e = rt.sysBufs.get(Number(handle));
    const i = Number(idx);
    if (!e || i < 0 || i >= e.len || !(e.typed instanceof Float64Array)) return 0.0;
    return e.typed[i]!;
  },
  sysBufSetF64(rt: RilRuntime, handle: RilValue, idx: RilValue, val: RilValue): RilValue {
    const e = rt.sysBufs.get(Number(handle));
    const i = Number(idx);
    if (e && i >= 0 && i < e.len && e.typed instanceof Float64Array) {
      e.typed[i] = Number(val);
    }
    return $UNIT;
  },
  sysBufGetWord(rt: RilRuntime, handle: RilValue, idx: RilValue, wordIdx: RilValue): RilValue {
    const e = rt.sysBufs.get(Number(handle));
    const i = Number(idx);
    const w = Number(wordIdx);
    if (!e?.values || i < 0 || i >= e.len || w < 0 || w >= e.recordWords) return $UNIT;
    return e.values[i * e.recordWords + w]!;
  },
  sysBufGetWordF64(rt: RilRuntime, handle: RilValue, idx: RilValue, wordIdx: RilValue): number {
    const e = rt.sysBufs.get(Number(handle));
    const i = Number(idx);
    const w = Number(wordIdx);
    if (!e?.values || i < 0 || i >= e.len || w < 0 || w >= e.recordWords) return 0.0;
    return Number(e.values[i * e.recordWords + w]!);
  },
  sysBufSetWord(
    rt: RilRuntime,
    handle: RilValue,
    idx: RilValue,
    wordIdx: RilValue,
    val: RilValue,
  ): RilValue {
    const e = rt.sysBufs.get(Number(handle));
    const i = Number(idx);
    const w = Number(wordIdx);
    if (e?.values && i >= 0 && i < e.len && w >= 0 && w < e.recordWords) {
      e.values[i * e.recordWords + w] = val;
    }
    return $UNIT;
  },
  sysBufFill(rt: RilRuntime, handle: RilValue, val: RilValue): RilValue {
    const e = rt.sysBufs.get(Number(handle));
    if (!e || e.len === 0) return $UNIT;
    if (e.typed !== null) {
      fillSysBufTyped(e.typed, val, 0, e.len);
    } else if (e.elemKind === 3 && e.values !== null) {
      const rec = $unwrapDraft(val) as RilRecord;
      for (let i = 0; i < e.len; i++) {
        for (let w = 0; w < e.recordWords; w++) e.values[i * e.recordWords + w] = rec.f[w]!;
      }
    } else if (e.values !== null) {
      e.values.fill(val);
    }
    return $UNIT;
  },
  sysBufFillF64(rt: RilRuntime, handle: RilValue, val: RilValue): RilValue {
    const e = rt.sysBufs.get(Number(handle));
    if (e && e.typed instanceof Float64Array) e.typed.fill(Number(val));
    return $UNIT;
  },
  sysBufCopyFrom(
    rt: RilRuntime,
    dstH: RilValue,
    dstOff: RilValue,
    srcH: RilValue,
    srcOff: RilValue,
    count: RilValue,
  ): boolean {
    const dst = rt.sysBufs.get(Number(dstH));
    const src = rt.sysBufs.get(Number(srcH));
    const d = Number(dstOff);
    const s = Number(srcOff);
    const n = Number(count);
    if (
      !dst ||
      !src ||
      dst.elemSize !== src.elemSize ||
      dst.elemKind !== src.elemKind ||
      d < 0 ||
      s < 0 ||
      n < 0 ||
      d + n > dst.len ||
      s + n > src.len
    ) {
      return false;
    }
    if (n === 0) return true;
    if (dst.typed !== null && src.typed !== null) {
      if (dst === src) {
        dst.typed.copyWithin(d, s, s + n);
      } else {
        (dst.typed as Uint8Array).set((src.typed as Uint8Array).subarray(s, s + n), d);
      }
      return true;
    }
    if (dst.values !== null && src.values !== null) {
      const stride = dst.recordWords > 0 ? dst.recordWords : 1;
      const slice = src.values.slice(s * stride, (s + n) * stride);
      for (let i = 0; i < slice.length; i++) {
        dst.values[d * stride + i] = slice[i]!;
      }
      return true;
    }
    return false;
  },
  sysBufCopyWithin(
    rt: RilRuntime,
    handle: RilValue,
    srcOff: RilValue,
    dstOff: RilValue,
    count: RilValue,
  ): boolean {
    return $ops.sysBufCopyFrom(rt, handle, dstOff, handle, srcOff, count);
  },
  sysBufEqual(rt: RilRuntime, aH: RilValue, bH: RilValue): boolean {
    const a = rt.sysBufs.get(Number(aH));
    const b = rt.sysBufs.get(Number(bH));
    if (!a || !b || a.len !== b.len || a.elemSize !== b.elemSize || a.elemKind !== b.elemKind) {
      return false;
    }
    if (a.typed !== null && b.typed !== null) {
      for (let i = 0; i < a.len; i++) {
        if (a.typed[i] !== b.typed[i]) return false;
      }
      return true;
    }
    if (a.values !== null && b.values !== null) {
      for (let i = 0; i < a.values.length; i++) {
        if (!$eq(rt, a.values[i]!, b.values[i]!)) return false;
      }
      return true;
    }
    return false;
  },
  sysBufResize(rt: RilRuntime, handle: RilValue, newLenV: RilValue, fill: RilValue): boolean {
    const e = rt.sysBufs.get(Number(handle));
    const newLen = Number(newLenV);
    if (!e || e.external || !Number.isSafeInteger(newLen) || newLen < 0) return false;
    if (newLen === e.len) return true;
    const keep = Math.min(e.len, newLen);
    if (e.typed !== null) {
      const next = mkSysBufTypedArray(e.elemSize, e.elemKind, newLen);
      if (!next) return false;
      if (keep > 0) {
        (next as Uint8Array).set((e.typed as Uint8Array).subarray(0, keep), 0);
      }
      if (newLen > e.len) {
        fillSysBufTyped(next, fill, e.len, newLen);
      }
      e.typed = next;
      e.len = newLen;
      return true;
    }
    if (e.values !== null) {
      if (e.elemKind === 3) {
        const rw = e.recordWords;
        const next = new Array<RilValue>(newLen * rw);
        for (let i = 0; i < keep * rw; i++) next[i] = e.values[i]!;
        if (newLen > e.len) {
          const rec = $unwrapDraft(fill) as RilRecord;
          for (let i = e.len; i < newLen; i++) {
            for (let w = 0; w < rw; w++) next[i * rw + w] = rec.f[w]!;
          }
        }
        e.values = next;
      } else {
        const next = new Array<RilValue>(newLen);
        for (let i = 0; i < keep; i++) next[i] = e.values[i]!;
        for (let i = e.len; i < newLen; i++) next[i] = fill;
        e.values = next;
      }
      e.len = newLen;
      return true;
    }
    return false;
  },
  sysBufResizeF64(rt: RilRuntime, handle: RilValue, newLenV: RilValue, fill: RilValue): boolean {
    return $ops.sysBufResize(rt, handle, newLenV, fill);
  },
  sysBufSplitView(rt: RilRuntime, handle: RilValue, offset: RilValue, len: RilValue): bigint {
    const src = rt.sysBufs.get(Number(handle));
    if (!src) return 0n;
    const o = Math.min(src.len, Math.max(0, Number(offset)));
    const l = Math.min(src.len - o, Math.max(0, Number(len)));
    let entry: RilSysBufEntry;
    if (src.typed !== null) {
      entry = {
        elemSize: src.elemSize,
        elemKind: src.elemKind,
        len: l,
        typed: src.typed.subarray(o, o + l) as TypedArrayView,
        values: null,
        recordWords: 0,
        external: true,
      };
    } else if (src.values !== null) {
      const stride = src.recordWords > 0 ? src.recordWords : 1;
      entry = {
        elemSize: src.elemSize,
        elemKind: src.elemKind,
        len: l,
        typed: null,
        values: src.values.slice(o * stride, (o + l) * stride),
        recordWords: src.recordWords,
        external: true,
      };
    } else {
      return 0n;
    }
    const id = rt.nextSyncId++;
    rt.sysBufs.set(id, entry);
    return BigInt(id);
  },
  sysBufSplitCommit(
    rt: RilRuntime,
    parentH: RilValue,
    viewH: RilValue,
    offset: RilValue,
  ): RilValue {
    const vid = Number(viewH);
    const v = rt.sysBufs.get(vid);
    rt.sysBufs.delete(vid);
    if (v?.values !== null && v?.values !== undefined) {
      const p = rt.sysBufs.get(Number(parentH));
      if (p?.values) {
        const o = Math.max(0, Number(offset));
        const stride = p.recordWords > 0 ? p.recordWords : 1;
        const base = o * stride;
        const limit = Math.min(v.values.length, Math.max(0, p.values.length - base));
        for (let i = 0; i < limit; i++) {
          p.values[base + i] = v.values[i]!;
        }
      }
    }
    return $UNIT;
  },
});
// @ril-end-section

// @ril-section: ATOMICS
registerOps({
  atomicInitStack(rt: RilRuntime, _slot: RilValue, rawInit: RilValue, bits = 64): bigint {
    const id = rt.nextSyncId++;
    rt.atomics.set(id, BigInt.asUintN(bits, BigInt(rawInit as bigint | number)));
    return BigInt(id);
  },
  atomicAlloc(rt: RilRuntime, rawInit: RilValue, bits = 64): bigint {
    const id = rt.nextSyncId++;
    rt.atomics.set(id, BigInt.asUintN(bits, BigInt(rawInit as bigint | number)));
    return BigInt(id);
  },
  atomicFree(rt: RilRuntime, handle: RilValue): RilValue {
    rt.atomics.delete(Number(handle));
    return $UNIT;
  },
  atomicLoad(rt: RilRuntime, handle: RilValue, _ord: RilValue, bits = 64): bigint {
    return BigInt.asUintN(bits, rt.atomics.get(Number(handle)) ?? 0n);
  },
  atomicStore(
    rt: RilRuntime,
    handle: RilValue,
    val: RilValue,
    _ord: RilValue,
    bits = 64,
  ): RilValue {
    rt.atomics.set(Number(handle), BigInt.asUintN(bits, BigInt(val as bigint | number)));
    return $UNIT;
  },
  atomicSwap(rt: RilRuntime, handle: RilValue, val: RilValue, _ord: RilValue, bits = 64): bigint {
    const id = Number(handle);
    const prev = BigInt.asUintN(bits, rt.atomics.get(id) ?? 0n);
    rt.atomics.set(id, BigInt.asUintN(bits, BigInt(val as bigint | number)));
    return prev;
  },
  atomicFetchAdd(
    rt: RilRuntime,
    handle: RilValue,
    delta: RilValue,
    _ord: RilValue,
    bits = 64,
  ): bigint {
    const id = Number(handle);
    const prev = BigInt.asUintN(bits, rt.atomics.get(id) ?? 0n);
    rt.atomics.set(id, BigInt.asUintN(bits, prev + BigInt(delta as bigint | number)));
    return prev;
  },
  atomicFetchSub(
    rt: RilRuntime,
    handle: RilValue,
    delta: RilValue,
    _ord: RilValue,
    bits = 64,
  ): bigint {
    const id = Number(handle);
    const prev = BigInt.asUintN(bits, rt.atomics.get(id) ?? 0n);
    rt.atomics.set(id, BigInt.asUintN(bits, prev - BigInt(delta as bigint | number)));
    return prev;
  },
  atomicCas(
    rt: RilRuntime,
    handle: RilValue,
    expected: RilValue,
    desired: RilValue,
    _ord: RilValue,
    outPrev: RilValue[],
    bits = 64,
  ): boolean {
    const id = Number(handle);
    const cur = BigInt.asUintN(bits, rt.atomics.get(id) ?? 0n);
    outPrev[0] = cur;
    if (cur === BigInt.asUintN(bits, BigInt(expected as bigint | number))) {
      rt.atomics.set(id, BigInt.asUintN(bits, BigInt(desired as bigint | number)));
      return true;
    }
    return false;
  },
});
// @ril-end-section

// @ril-section: PAR_SYNC
registerOps({
  mutexNew(rt: RilRuntime, initVal: RilValue, _payloadBytes: RilValue): bigint {
    const id = rt.nextSyncId++;
    rt.mutexes.set(id, { val: initVal, locked: false });
    return BigInt(id);
  },
  mutexLock(rt: RilRuntime, handle: RilValue): RilValue {
    const entry = rt.mutexes.get(Number(handle));
    if (!entry) return $UNIT;
    if (entry.locked) {
      rt.raise("re-entrant Mutex::lock deadlock");
      return $UNIT;
    }
    entry.locked = true;
    return entry.val;
  },
  mutexTryLock(rt: RilRuntime, handle: RilValue, outVal: RilValue[]): boolean {
    const entry = rt.mutexes.get(Number(handle));
    if (!entry || entry.locked) return false;
    entry.locked = true;
    outVal[0] = entry.val;
    return true;
  },
  mutexUnlock(rt: RilRuntime, handle: RilValue): RilValue {
    const entry = rt.mutexes.get(Number(handle));
    if (entry) entry.locked = false;
    return $UNIT;
  },
  mutexSet(rt: RilRuntime, handle: RilValue, val: RilValue): RilValue {
    const entry = rt.mutexes.get(Number(handle));
    if (!entry) return $UNIT;
    if (entry.locked) {
      rt.raise("re-entrant Mutex::set deadlock");
      return $UNIT;
    }
    entry.val = val;
    return $UNIT;
  },
  mutexFree(rt: RilRuntime, handle: RilValue): RilValue {
    rt.mutexes.delete(Number(handle));
    return $UNIT;
  },
  chanNew(rt: RilRuntime, cap: RilValue, _elemBytes: RilValue): bigint {
    const c = Number(cap);
    if (c <= 0) return 0n;
    const id = rt.nextSyncId++;
    rt.channels.set(id, {
      cap: c,
      buf: [],
      txClosed: false,
      rxClosed: false,
      sendWaiters: [],
      recvWaiters: [],
    });
    return BigInt(id);
  },
  chanSend(
    rt: RilRuntime,
    handle: RilValue,
    val: RilValue,
    modeFlags: RilValue,
  ): RilValue | AwaitSignal {
    const ch = rt.channels.get(Number(handle));
    if (!ch || ch.rxClosed || ch.txClosed) return 2n;
    const flags = Number(modeFlags);
    const isTry = (flags & 1) !== 0;
    const isNew = (flags & 2) !== 0;
    if (ch.buf.length < ch.cap) {
      ch.buf.push([val, isNew]);
      getConcHooks()?.wakeOneChanWaiter(ch.recvWaiters);
      return 0n;
    }
    if (isTry) return 1n;
    const hooks = getConcHooks();
    if (hooks) return hooks.waitChanSend(rt, ch, val, isNew);
    rt.raise("Channel::send blocked on full channel in single-threaded JS runtime");
    return 2n;
  },
  chanRecv(
    rt: RilRuntime,
    handle: RilValue,
    outBuf: RilValue[],
    modeFlags: RilValue,
  ): RilValue | AwaitSignal {
    const ch = rt.channels.get(Number(handle));
    if (!ch) return 2n;
    const flags = Number(modeFlags);
    const isTry = (flags & 1) !== 0;
    const isRecvNew = (flags & 2) !== 0;
    if (ch.buf.length > 0) {
      const [rawVal, wasNew] = ch.buf.shift()!;
      outBuf[0] = isRecvNew && !wasNew ? $clone(rt, rawVal) : rawVal;
      getConcHooks()?.wakeOneChanWaiter(ch.sendWaiters);
      return 0n;
    }
    if (ch.txClosed) return 2n;
    if (isTry) return 1n;
    const hooks = getConcHooks();
    if (hooks) return hooks.waitChanRecv(rt, ch, outBuf, isRecvNew);
    rt.raise("Channel::recv blocked on empty channel in single-threaded JS runtime");
    return 2n;
  },
  chanCloseTx(rt: RilRuntime, handle: RilValue): RilValue {
    const id = Number(handle);
    const ch = rt.channels.get(id);
    if (ch) {
      ch.txClosed = true;
      const hooks = getConcHooks();
      hooks?.wakeAllChanWaiters(ch.recvWaiters);
      hooks?.wakeAllChanWaiters(ch.sendWaiters);
      if (ch.rxClosed && ch.buf.length === 0) rt.channels.delete(id);
    }
    return $UNIT;
  },
  chanCloseRx(rt: RilRuntime, handle: RilValue): RilValue {
    const id = Number(handle);
    const ch = rt.channels.get(id);
    if (ch) {
      ch.rxClosed = true;
      ch.buf.length = 0;
      const hooks = getConcHooks();
      hooks?.wakeAllChanWaiters(ch.sendWaiters);
      hooks?.wakeAllChanWaiters(ch.recvWaiters);
      rt.channels.delete(id);
    }
    return $UNIT;
  },
  sharedCellNew(rt: RilRuntime, init: RilValue): bigint {
    const id = rt.nextSyncId++;
    rt.sharedCells.set(id, init);
    return BigInt(id);
  },
  sharedCellLoad(rt: RilRuntime, handle: RilValue): RilValue {
    return rt.sharedCells.get(Number(handle)) ?? $UNIT;
  },
  sharedCellStore(rt: RilRuntime, handle: RilValue, val: RilValue): RilValue {
    rt.sharedCells.set(Number(handle), val);
    return $UNIT;
  },
  sharedCellCas(rt: RilRuntime, handle: RilValue, expected: RilValue, next: RilValue): boolean {
    const id = Number(handle);
    const cur = rt.sharedCells.get(id);
    if (cur === expected) {
      rt.sharedCells.set(id, next);
      return true;
    }
    return false;
  },
});
// @ril-end-section

// @ril-section: OS_HOST
registerOps({
  sysRandomFill(rt: RilRuntime, dst: RilValue): RilValue {
    const cryptoObj = (
      globalThis as unknown as { crypto?: { getRandomValues?: (a: Uint8Array) => Uint8Array } }
    ).crypto;
    if (!cryptoObj || typeof cryptoObj.getRandomValues !== "function") {
      return -9n;
    }
    if (typeof dst === "bigint" && rt.sysBufs) {
      const entry = rt.sysBufs.get(Number(dst));
      if (!entry || !(entry.typed instanceof Uint8Array)) return -8n;
      const view = entry.typed;
      let off = 0;
      while (off < view.length) {
        const chunkLen = Math.min(65536, view.length - off);
        cryptoObj.getRandomValues(view.subarray(off, off + chunkLen));
        off += chunkLen;
      }
      return 0n;
    }
    const target = $unwrapDraft(dst);
    if ($isRilObj(target) && target.k === K_VIEW) {
      if (target.kind === "sysbuf" && rt.sysBufs) {
        const entry = rt.sysBufs.get(Number(target.target));
        if (!entry || !(entry.typed instanceof Uint8Array)) return -8n;
        const sub = entry.typed.subarray(target.off, target.off + target.len);
        let off = 0;
        while (off < sub.length) {
          const chunkLen = Math.min(65536, sub.length - off);
          cryptoObj.getRandomValues(sub.subarray(off, off + chunkLen));
          off += chunkLen;
        }
        return 0n;
      }
      const n = target.len;
      let off = 0;
      while (off < n) {
        const chunkLen = Math.min(65536, n - off);
        const chunk = new Uint8Array(chunkLen);
        cryptoObj.getRandomValues(chunk);
        for (let i = 0; i < chunkLen; i++) {
          target.set(target.off + off + i, BigInt(chunk[i]!));
        }
        off += chunkLen;
      }
      return 0n;
    }
    if (!$isRilObj(target) || target.k !== K_ARR) {
      return -8n;
    }
    const n = target.e.length;
    let off = 0;
    while (off < n) {
      const chunkLen = Math.min(65536, n - off);
      const chunk = new Uint8Array(chunkLen);
      cryptoObj.getRandomValues(chunk);
      for (let i = 0; i < chunkLen; i++) {
        target.e[off + i] = BigInt(chunk[i]!);
      }
      off += chunkLen;
    }
    return 0n;
  },
});
// @ril-end-section
