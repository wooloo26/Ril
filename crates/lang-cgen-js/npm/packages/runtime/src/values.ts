// @ril/runtime/values — Exact Ril value representation, structural equality,
// Unicode scalar strings, structural Maps, graph clone, and edge-independent CoW derive drafts.

export const $UNIT: unique symbol = Symbol.for("ril.unit") as never;
export const $UNWIND_PROPAGATE: unique symbol = Symbol.for("ril.unwind") as never;

// Value kind discriminants
export const K_STR = 1 as const;
export const K_BYTES = 2 as const;
export const K_REC = 3 as const;
export const K_TUP = 4 as const;
export const K_ARR = 5 as const;
export const K_MAP = 6 as const;
export const K_SUM = 7 as const;
export const K_CLO = 8 as const;
export const K_CTL = 9 as const;
export const K_HANDLE = 10 as const;
export const K_DRAFT = 11 as const;
export const K_VIEW = 12 as const;

// Reserved tag IDs (matching lang-abi/src/value.rs)
export const TAG_NONE = 0 as const;
export const TAG_SOME = 1 as const;
export const TAG_OK = 2 as const;
export const TAG_ERR = 3 as const;
export const TAG_SET = 4 as const;

export interface RilStr {
  readonly k: typeof K_STR;
  readonly s: string;
  cp: number[] | null;
}

export interface RilBytes {
  readonly k: typeof K_BYTES;
  readonly b: Uint8Array;
}

export interface RilRecord {
  readonly k: typeof K_REC;
  readonly shape: number;
  f: RilValue[];
}

export interface RilTuple {
  readonly k: typeof K_TUP;
  f: RilValue[];
}

export interface RilArray {
  readonly k: typeof K_ARR;
  e: RilValue[];
}

export interface RilMap {
  readonly k: typeof K_MAP;
  e: [RilValue, RilValue][];
}

export interface RilSum {
  readonly k: typeof K_SUM;
  readonly tag: number;
  f: RilValue[];
}

export type RilGeneratorFn = ((
  rt: RilRuntimeBase,
  env: RilValue,
  ...args: RilValue[]
) => Generator<any, RilValue, any>) & {
  $rilName?: string;
  $rilLoc?: string | null;
};

export interface RilClosure {
  readonly k: typeof K_CLO;
  readonly fn: RilGeneratorFn;
  readonly env: RilValue;
  arity?: number;
}

export interface RilContinuation {
  readonly k: typeof K_CTL;
  readonly callFrames: any[];
  readonly handlerFrames: any[];
  readonly promptId: number;
  consumed: boolean;
}

export interface RilHandle {
  readonly k: typeof K_HANDLE;
  readonly ref: unknown;
}

export interface RilDraft {
  readonly k: typeof K_DRAFT;
  readonly cur: RilObject;
  readonly children: Map<unknown, RilObject>;
  active: boolean;
}

export interface RilSliceView {
  readonly k: typeof K_VIEW;
  readonly kind: "bytes" | "sysbuf" | "arr";
  readonly target: RilValue;
  readonly off: number;
  readonly len: number;
  readonly get: (idx: number) => RilValue;
  readonly set: (idx: number, val: RilValue) => void;
}

export type RilObject =
  | RilStr
  | RilBytes
  | RilRecord
  | RilTuple
  | RilArray
  | RilMap
  | RilSum
  | RilClosure
  | RilContinuation
  | RilHandle
  | RilDraft
  | RilSliceView;

export type RilValue = typeof $UNIT | boolean | bigint | number | RilObject;

export interface RilRuntimeBase {
  readonly tagNames: string[];
  readonly recordShapes: readonly (readonly [string, boolean])[] | [string, boolean][][];
  readonly activeDrafts: Map<RilObject, RilDraft>;
  raise(message: string): void;
}

interface TextEncoderLike {
  encode(input: string): Uint8Array;
}

interface TextDecoderLike {
  decode(input: Uint8Array): string;
}

interface TextCodecGlobal {
  readonly TextEncoder: new () => TextEncoderLike;
  readonly TextDecoder: new (
    label: string,
    options?: { fatal?: boolean; ignoreBOM?: boolean },
  ) => TextDecoderLike;
}

const CODEC_GLOBAL: TextCodecGlobal = globalThis as unknown as TextCodecGlobal;
const UTF8_DECODER: TextDecoderLike = new CODEC_GLOBAL.TextDecoder("utf-8", {
  fatal: true,
  ignoreBOM: true,
});
const UTF8_ENCODER: TextEncoderLike = new CODEC_GLOBAL.TextEncoder();

const UNIT_TAGS: Map<number, RilSum> = new Map();

export function $unitTag(tagId: number): RilSum {
  let v = UNIT_TAGS.get(tagId);
  if (v === undefined) {
    v = { k: K_SUM, tag: tagId, f: [] };
    UNIT_TAGS.set(tagId, v);
  }
  return v;
}

export const $NONE: RilSum = $unitTag(TAG_NONE);

export function $some(v: RilValue): RilSum {
  return { k: K_SUM, tag: TAG_SOME, f: [v] };
}

export function $ok(v: RilValue): RilSum {
  return { k: K_SUM, tag: TAG_OK, f: [v] };
}

export function $err(v: RilValue): RilSum {
  return { k: K_SUM, tag: TAG_ERR, f: [v] };
}

export function $mkStr(s: string): RilStr {
  return { k: K_STR, s, cp: null };
}

export function $mkBytes(b: Uint8Array | ArrayLike<number>): RilBytes {
  return { k: K_BYTES, b: b instanceof Uint8Array ? b : new Uint8Array(b) };
}

export function $mkRec(shape: number, f: RilValue[]): RilRecord {
  return { k: K_REC, shape, f };
}

export function $mkTup(f: RilValue[]): RilTuple {
  return { k: K_TUP, f };
}

export function $mkArr(e: RilValue[]): RilArray {
  return { k: K_ARR, e };
}

export function $mkMap(e: [RilValue, RilValue][] = []): RilMap {
  return { k: K_MAP, e };
}

export function $mkSum(tag: number, f: RilValue[]): RilSum {
  return f.length === 0 ? $unitTag(tag) : { k: K_SUM, tag, f };
}

export function $mkClo(fn: RilGeneratorFn, env: RilValue): RilClosure {
  return { k: K_CLO, fn, env };
}

export function $mkCtl(callFrames: any[], handlerFrames: any[], promptId: number): RilContinuation {
  return {
    k: K_CTL,
    callFrames,
    handlerFrames,
    promptId,
    consumed: false,
  };
}

export function $mkHandle(ref: unknown): RilHandle {
  return { k: K_HANDLE, ref };
}

export function $mkView(
  kind: "bytes" | "sysbuf" | "arr",
  target: RilValue,
  off: number,
  len: number,
  get: (idx: number) => RilValue,
  set: (idx: number, val: RilValue) => void,
): RilSliceView {
  return { k: K_VIEW, kind, target, off, len, get, set };
}

export function $isRilObj(v: unknown): v is RilObject {
  return v !== null && typeof v === "object" && "k" in v;
}

export function $codePoints(strVal: RilStr): number[] {
  if (strVal.cp === null) {
    const out: number[] = [];
    for (const ch of strVal.s) {
      const cp = ch.codePointAt(0);
      if (cp !== undefined) out.push(cp);
    }
    strVal.cp = out;
  }
  return strVal.cp;
}

// --- Edge-independent CoW derive draft helpers ---
export function $unwrapDraft(v: RilValue): RilValue {
  return $isRilObj(v) && v.k === K_DRAFT ? v.cur : v;
}

// @ril-section: DERIVE
function $shallowCloneNode(node: RilValue): RilValue {
  if (!$isRilObj(node)) return node;
  switch (node.k) {
    case K_REC:
      return $mkRec(node.shape, node.f.slice());
    case K_TUP:
      return $mkTup(node.f.slice());
    case K_ARR:
      return $mkArr(node.e.slice());
    case K_MAP:
      return $mkMap(node.e.map(([k, v]): [RilValue, RilValue] => [k, v]));
    case K_SUM:
      return node.f.length === 0 ? node : $mkSum(node.tag, node.f.slice());
    default:
      return node;
  }
}

export function $draftBegin(rt: RilRuntimeBase, base: RilValue): RilValue {
  const unwrapped = $unwrapDraft(base);
  const copy = $shallowCloneNode(unwrapped);
  if (!$isRilObj(copy)) return copy;
  const draft: RilDraft = { k: K_DRAFT, cur: copy, children: new Map(), active: true };
  rt.activeDrafts.set(copy, draft);
  return draft;
}

export function $draftRead(_rt: RilRuntimeBase, v: RilValue): RilValue {
  return $unwrapDraft(v);
}

export function $draftCommit(rt: RilRuntimeBase, draft: RilValue): RilValue {
  if ($isRilObj(draft) && draft.k === K_DRAFT) {
    draft.active = false;
    rt.activeDrafts.delete(draft.cur);
    return draft.cur;
  }
  return draft;
}

export function $draftAbort(rt: RilRuntimeBase, draft: RilValue): RilValue {
  if ($isRilObj(draft) && draft.k === K_DRAFT) {
    draft.active = false;
    rt.activeDrafts.delete(draft.cur);
  }
  return $UNIT;
}

function $draftChildImpl(
  rt: RilRuntimeBase,
  parent: RilValue,
  edgeKey: unknown,
  child: RilValue,
): RilValue {
  if (rt.activeDrafts.size === 0) return child;
  const pNode = $unwrapDraft(parent);
  if (!$isRilObj(pNode)) return child;
  const pDraft = rt.activeDrafts.get(pNode);
  if (!pDraft?.active) return child;
  if (!$isRilObj(child)) return child;
  if (
    child.k !== K_REC &&
    child.k !== K_TUP &&
    child.k !== K_ARR &&
    child.k !== K_MAP &&
    child.k !== K_SUM
  ) {
    return child;
  }
  const existing = pDraft.children.get(edgeKey);
  if (existing !== undefined) return existing;

  const cloned = $shallowCloneNode($unwrapDraft(child));
  if (!$isRilObj(cloned)) return child;
  const childDraft: RilDraft = { k: K_DRAFT, cur: cloned, children: new Map(), active: true };
  rt.activeDrafts.set(cloned, childDraft);
  pDraft.children.set(edgeKey, cloned);

  if (pNode.k === K_REC || pNode.k === K_TUP || pNode.k === K_SUM) {
    pNode.f[edgeKey as number] = cloned;
  } else if (pNode.k === K_ARR) {
    pNode.e[edgeKey as number] = cloned;
  } else if (pNode.k === K_MAP) {
    for (const entry of pNode.e) {
      if ($eq(rt, entry[0], edgeKey as RilValue)) {
        entry[1] = cloned;
        break;
      }
    }
  }
  return cloned;
}

function $draftInsertImpl(rt: RilRuntimeBase, target: RilValue, value: RilValue): RilValue {
  if (rt.activeDrafts.size === 0) return value;
  const tNode = $unwrapDraft(target);
  if (!$isRilObj(tNode) || !rt.activeDrafts.has(tNode)) return value;
  const vNode = $unwrapDraft(value);
  if ($isRilObj(vNode) && rt.activeDrafts.has(vNode)) {
    return $clone(rt, vNode);
  }
  return vNode;
}
// @ril-end-section

// Edge-independent child draft: navigating (parent, edgeKey) isolates that edge from diamond siblings
export function $draftChild(
  rt: RilRuntimeBase,
  parent: RilValue,
  edgeKey: unknown,
  child: RilValue,
): RilValue {
  let out = child;
  // @ril-section: DERIVE
  out = $draftChildImpl(rt, parent, edgeKey, child);
  // @ril-end-section
  return out;
}

// Self-insertion guard: inserting a live draft node into another live draft clones it to avoid aliasing
export function $draftInsert(rt: RilRuntimeBase, target: RilValue, value: RilValue): RilValue {
  let out = value;
  // @ril-section: DERIVE
  out = $draftInsertImpl(rt, target, value);
  // @ril-end-section
  return out;
}

// @ril-section: COLLECTIONS | PAR_SYNC | CONC
// --- Graph-preserving deep clone ---
export function $clone(rt: RilRuntimeBase, val: RilValue): RilValue {
  const seen = new Map<RilObject, RilValue>();
  function walk(v: RilValue): RilValue {
    v = $unwrapDraft(v);
    if (!$isRilObj(v)) return v;
    if (v.k === K_STR || v.k === K_BYTES || v.k === K_HANDLE) return v;
    if (v.k === K_CLO || v.k === K_CTL) {
      rt.raise("cannot clone callable or continuation");
      return $UNIT;
    }
    const hit = seen.get(v);
    if (hit !== undefined) return hit;
    switch (v.k) {
      case K_REC: {
        const out = $mkRec(v.shape, new Array<RilValue>(v.f.length));
        seen.set(v, out);
        for (let i = 0; i < v.f.length; i++) out.f[i] = walk(v.f[i]!);
        return out;
      }
      case K_TUP: {
        const out = $mkTup(new Array<RilValue>(v.f.length));
        seen.set(v, out);
        for (let i = 0; i < v.f.length; i++) out.f[i] = walk(v.f[i]!);
        return out;
      }
      case K_ARR: {
        const out = $mkArr(new Array<RilValue>(v.e.length));
        seen.set(v, out);
        for (let i = 0; i < v.e.length; i++) out.e[i] = walk(v.e[i]!);
        return out;
      }
      case K_VIEW: {
        const out = $mkArr(new Array<RilValue>(v.len));
        seen.set(v, out);
        for (let i = 0; i < v.len; i++) out.e[i] = walk(v.get(v.off + i));
        return out;
      }
      case K_MAP: {
        const out = $mkMap([]);
        seen.set(v, out);
        for (const [k, val2] of v.e) out.e.push([walk(k), walk(val2)]);
        return out;
      }
      case K_SUM: {
        if (v.f.length === 0) return v;
        const out = $mkSum(v.tag, new Array<RilValue>(v.f.length));
        seen.set(v, out);
        for (let i = 0; i < v.f.length; i++) out.f[i] = walk(v.f[i]!);
        return out;
      }
      default:
        return v;
    }
  }
  return walk(val);
}

// @ril-end-section

// --- Structural equality with cyclic bisimulation ---
export function $eq(
  rt: RilRuntimeBase,
  a: RilValue,
  b: RilValue,
  seen: Map<RilObject, Set<RilObject>> | null = null,
): boolean {
  a = $unwrapDraft(a);
  b = $unwrapDraft(b);
  if (a === b) return true;
  if (typeof a === "number" && typeof b === "number") return a === b;
  if (typeof a === "bigint" && typeof b === "bigint") return a === b;
  if (typeof a === "boolean" && typeof b === "boolean") return a === b;
  if (!$isRilObj(a) || !$isRilObj(b)) return false;
  if ((a.k === K_ARR || a.k === K_VIEW) && (b.k === K_ARR || b.k === K_VIEW)) {
    const la = a.k === K_ARR ? a.e.length : a.len;
    const lb = b.k === K_ARR ? b.e.length : b.len;
    if (la !== lb) return false;
    const activeSeen = seen ?? new Map<RilObject, Set<RilObject>>();
    let pairSet = activeSeen.get(a);
    if (pairSet?.has(b)) return true;
    if (!pairSet) {
      pairSet = new Set();
      activeSeen.set(a, pairSet);
    }
    pairSet.add(b);
    for (let i = 0; i < la; i++) {
      const va = a.k === K_ARR ? a.e[i]! : a.get(a.off + i);
      const vb = b.k === K_ARR ? b.e[i]! : b.get(b.off + i);
      if (!$eq(rt, va, vb, activeSeen)) return false;
    }
    return true;
  }
  if (a.k !== b.k) return false;
  switch (a.k) {
    case K_STR:
      return a.s === (b as RilStr).s;
    case K_BYTES: {
      const bb = (b as RilBytes).b;
      if (a.b.length !== bb.length) return false;
      for (let i = 0; i < a.b.length; i++) {
        if (a.b[i] !== bb[i]) return false;
      }
      return true;
    }
    case K_HANDLE:
      return a.ref === (b as RilHandle).ref;
    case K_CLO:
    case K_CTL:
      rt.raise("equality is not supported on callables or continuations");
      return false;
    default:
      break;
  }
  const activeSeen = seen ?? new Map<RilObject, Set<RilObject>>();
  let pairSet = activeSeen.get(a);
  if (pairSet?.has(b)) return true;
  if (!pairSet) {
    pairSet = new Set();
    activeSeen.set(a, pairSet);
  }
  pairSet.add(b);
  switch (a.k) {
    case K_TUP: {
      const bt = b as RilTuple;
      if (a.f.length !== bt.f.length) return false;
      for (let i = 0; i < a.f.length; i++) {
        if (!$eq(rt, a.f[i]!, bt.f[i]!, activeSeen)) return false;
      }
      return true;
    }
    case K_ARR: {
      const ba = b as RilArray;
      if (a.e.length !== ba.e.length) return false;
      for (let i = 0; i < a.e.length; i++) {
        if (!$eq(rt, a.e[i]!, ba.e[i]!, activeSeen)) return false;
      }
      return true;
    }
    case K_SUM: {
      const bs = b as RilSum;
      if (a.tag !== bs.tag || a.f.length !== bs.f.length) return false;
      for (let i = 0; i < a.f.length; i++) {
        if (!$eq(rt, a.f[i]!, bs.f[i]!, activeSeen)) return false;
      }
      return true;
    }
    case K_REC: {
      const br = b as RilRecord;
      if (a.shape === br.shape) {
        if (a.f.length !== br.f.length) return false;
        for (let i = 0; i < a.f.length; i++) {
          if (!$eq(rt, a.f[i]!, br.f[i]!, activeSeen)) return false;
        }
        return true;
      }
      const shapes = rt.recordShapes as [string, boolean][][];
      const sa = shapes[a.shape] ?? [];
      const sb = shapes[br.shape] ?? [];
      if (sa.length !== sb.length) return false;
      for (let i = 0; i < sa.length; i++) {
        const key = sa[i]?.[0];
        const j = sb.findIndex(([k]) => k === key);
        if (j < 0 || !$eq(rt, a.f[i]!, br.f[j]!, activeSeen)) return false;
      }
      return true;
    }
    case K_MAP: {
      const bm = b as RilMap;
      if (a.e.length !== bm.e.length) return false;
      for (const [k, v] of a.e) {
        const found = bm.e.find(([k2]) => $eq(rt, k, k2, activeSeen));
        if (!found || !$eq(rt, v, found[1], activeSeen)) return false;
      }
      return true;
    }
    default:
      return false;
  }
}

// --- Ordering comparison (Unicode scalar order for str, byte order for bytes) ---
export function $cmp(rt: RilRuntimeBase, a: RilValue, b: RilValue): number {
  a = $unwrapDraft(a);
  b = $unwrapDraft(b);
  if (typeof a === "bigint" && typeof b === "bigint") return a < b ? -1 : a > b ? 1 : 0;
  if (typeof a === "number" && typeof b === "number") {
    if (Number.isNaN(a) || Number.isNaN(b)) return Number.NaN;
    return a < b ? -1 : a > b ? 1 : 0;
  }
  if ($isRilObj(a) && $isRilObj(b) && a.k === K_STR && b.k === K_STR) {
    const ca = $codePoints(a);
    const cb = $codePoints(b);
    const n = Math.min(ca.length, cb.length);
    for (let i = 0; i < n; i++) {
      if (ca[i] !== cb[i]) return ca[i]! < cb[i]! ? -1 : 1;
    }
    return ca.length < cb.length ? -1 : ca.length > cb.length ? 1 : 0;
  }
  if ($isRilObj(a) && $isRilObj(b) && a.k === K_BYTES && b.k === K_BYTES) {
    const n = Math.min(a.b.length, b.b.length);
    for (let i = 0; i < n; i++) {
      if (a.b[i] !== b.b[i]) return a.b[i]! < b.b[i]! ? -1 : 1;
    }
    return a.b.length < b.b.length ? -1 : a.b.length > b.b.length ? 1 : 0;
  }
  rt.raise("unsupported operands for ordering comparison");
  return Number.NaN;
}

// --- Rust-compatible float formatting & Inspect / Text ---
export function $fmtFloat(x: number): string {
  if (Number.isNaN(x)) return "NaN";
  if (x === Number.POSITIVE_INFINITY) return "inf";
  if (x === Number.NEGATIVE_INFINITY) return "-inf";
  if (Object.is(x, -0)) return "-0.0";
  const s = String(x);
  if (!s.includes(".") && !s.includes("e") && !s.includes("E")) return `${s}.0`;
  return s;
}

export function $text(rt: RilRuntimeBase, v: RilValue): RilStr {
  v = $unwrapDraft(v);
  if (v === $UNIT) return $mkStr("()");
  if (typeof v === "boolean") return $mkStr(v ? "true" : "false");
  if (typeof v === "bigint") return $mkStr(v.toString());
  if (typeof v === "number") return $mkStr($fmtFloat(v));
  if ($isRilObj(v) && v.k === K_STR) return v;
  return $mkStr($inspectStr(rt, v, new Set(), 0));
}

function literalEscape(code: number): string | undefined {
  if (code === 92) return "\\\\";
  if (code === 34) return '\\"';
  if (code === 10) return "\\n";
  if (code === 13) return "\\r";
  if (code === 9) return "\\t";
  if (code === 0) return "\\0";
  return undefined;
}

export function $inspectStr(
  rt: RilRuntimeBase,
  v: RilValue,
  active: Set<RilObject>,
  depth: number,
): string {
  v = $unwrapDraft(v);
  if (depth > 96) return "...";
  if (v === $UNIT) return "()";
  if (typeof v === "boolean") return v ? "true" : "false";
  if (typeof v === "bigint") return v.toString();
  if (typeof v === "number") return $fmtFloat(v);
  if (!$isRilObj(v)) return String(v);
  if (v.k === K_STR) {
    let out = '"';
    for (const ch of v.s) {
      const code = ch.charCodeAt(0);
      const escaped = literalEscape(code);
      if (escaped !== undefined) out += escaped;
      else if (ch === "{") out += "{{";
      else if (ch === "}") out += "}}";
      else if (code < 32 || (code >= 127 && code < 160)) out += `\\u{${code.toString(16)}}`;
      else out += ch;
    }
    return `${out}"`;
  }
  if (v.k === K_BYTES) {
    let out = 'bytes"';
    for (const b of v.b) {
      const escaped = literalEscape(b);
      if (escaped !== undefined) out += escaped;
      else if (b >= 0x20 && b <= 0x7e) out += String.fromCharCode(b);
      else out += `\\x${b.toString(16).padStart(2, "0")}`;
    }
    return `${out}"`;
  }
  if (v.k === K_HANDLE) return "<Ffi::Handle>";
  if (v.k === K_CLO) return "<fn>";
  if (v.k === K_CTL) return "<ctl>";
  if (active.has(v)) return "...";
  active.add(v);
  let res: string;
  switch (v.k) {
    case K_ARR:
      res = `[${v.e.map((x) => $inspectStr(rt, x, active, depth + 1)).join(", ")}]`;
      break;
    case K_VIEW: {
      const items: string[] = [];
      for (let i = 0; i < v.len; i++) {
        items.push($inspectStr(rt, v.get(v.off + i), active, depth + 1));
      }
      res = `[${items.join(", ")}]`;
      break;
    }
    case K_TUP:
      res = `(${v.f.map((x) => $inspectStr(rt, x, active, depth + 1)).join(", ")})`;
      break;
    case K_REC: {
      const shapes = rt.recordShapes as [string, boolean][][];
      const shape = shapes[v.shape] ?? [];
      const parts = v.f.map(
        (fv, i) => `${shape[i]?.[0] ?? i}: ${$inspectStr(rt, fv, active, depth + 1)}`,
      );
      res = `.{ ${parts.join(", ")} }`;
      break;
    }
    case K_MAP: {
      if (v.e.length === 0) {
        res = "[:]";
      } else {
        const parts = v.e.map(
          ([k, val]) =>
            `${$inspectStr(rt, k, active, depth + 1)}: ${$inspectStr(rt, val, active, depth + 1)}`,
        );
        res = `[${parts.join(", ")}]`;
      }
      break;
    }
    case K_SUM: {
      const tagName = rt.tagNames[v.tag] ?? `Tag#${v.tag}`;
      if (v.f.length === 0) res = tagName;
      else res = `${tagName}(${v.f.map((x) => $inspectStr(rt, x, active, depth + 1)).join(", ")})`;
      break;
    }
    default:
      res = String(v);
  }
  active.delete(v);
  return res;
}

export function $inspectTyped(rt: RilRuntimeBase, val: RilValue, plan: RilValue): RilStr {
  const nodes = $unwrapDraft(plan);
  if (!$isRilObj(nodes) || nodes.k !== K_ARR || nodes.e.length < 2) {
    return $mkStr($inspectStr(rt, val, new Set(), 0));
  }
  const planArr = nodes;
  function fmt(v: RilValue, nodeIdx: RilValue, active: Set<RilObject>, depth: number): string {
    v = $unwrapDraft(v);
    if (depth > 96) return "...";
    const desc = planArr.e[Number(nodeIdx)];
    if ($isRilObj(desc) && desc.k === K_STR) return desc.s;
    if (
      $isRilObj(desc) &&
      desc.k === K_SUM &&
      desc.tag === TAG_SET &&
      $isRilObj(v) &&
      v.k === K_MAP
    ) {
      const elemIdx = desc.f[0]!;
      const items = v.e.map(([k]) => fmt(k, elemIdx, active, depth + 1));
      return `Set([${items.join(", ")}])`;
    }
    return $inspectStr(rt, v, active, depth);
  }
  return $mkStr(fmt(val, 1n, new Set(), 0));
}

// --- Exact numeric helpers ---
// @ril-section: MATH_FMT
export function $mathRound(x: number): number {
  if (!Number.isFinite(x) || x === 0) return x;
  const t = Math.trunc(x);
  const frac = Math.abs(x - t);
  if (frac >= 0.5) return t + (x < 0 ? -1 : 1);
  return t;
}

const F64_VIEW = new DataView(new ArrayBuffer(8));

function unpackF64Exact(x: number): { m: bigint; e: number } {
  F64_VIEW.setFloat64(0, x, false);
  const bits = F64_VIEW.getBigUint64(0, false);
  const neg = bits >> 63n !== 0n;
  const expBits = Number((bits >> 52n) & 0x7ffn);
  const frac = bits & 0xfffffffffffffn;
  const mag = expBits === 0 ? frac : (1n << 52n) | frac;
  const e = expBits === 0 ? -1074 : expBits - 1075;
  return { m: neg ? -mag : mag, e };
}

function packExactF64(m: bigint, e: number): number {
  if (m === 0n) return 0;
  const neg = m < 0n;
  const mag = neg ? -m : m;
  const bits = mag.toString(2).length;
  let top = e + bits - 1;
  if (top >= -1022) {
    let q: bigint;
    if (bits <= 53) {
      q = mag << BigInt(53 - bits);
    } else {
      const shift = bits - 53;
      const sh = BigInt(shift);
      q = mag >> sh;
      const half = 1n << BigInt(shift - 1);
      const rem = mag & ((1n << sh) - 1n);
      if (rem > half || (rem === half && (q & 1n) !== 0n)) q += 1n;
      if (q === 1n << 53n) {
        q >>= 1n;
        top += 1;
      }
    }
    if (top > 1023) return neg ? Number.NEGATIVE_INFINITY : Number.POSITIVE_INFINITY;
    const outBits = (neg ? 1n << 63n : 0n) | (BigInt(top + 1023) << 52n) | (q & 0xfffffffffffffn);
    F64_VIEW.setBigUint64(0, outBits, false);
    return F64_VIEW.getFloat64(0, false);
  }
  const shift = -1074 - e;
  let q: bigint;
  if (shift <= 0) {
    q = mag << BigInt(-shift);
  } else if (shift > bits + 1) {
    return neg ? -0 : 0;
  } else {
    const sh = BigInt(shift);
    q = mag >> sh;
    const half = 1n << BigInt(shift - 1);
    const rem = mag & ((1n << sh) - 1n);
    if (rem > half || (rem === half && (q & 1n) !== 0n)) q += 1n;
  }
  const outBits = (neg ? 1n << 63n : 0n) | q;
  F64_VIEW.setBigUint64(0, outBits, false);
  return F64_VIEW.getFloat64(0, false);
}

function packExactF32(m: bigint, e: number): number {
  if (m === 0n) return 0;
  const neg = m < 0n;
  const mag = neg ? -m : m;
  const bits = mag.toString(2).length;
  let top = e + bits - 1;
  if (top >= -126) {
    let q: bigint;
    if (bits <= 24) {
      q = mag << BigInt(24 - bits);
    } else {
      const shift = bits - 24;
      const sh = BigInt(shift);
      q = mag >> sh;
      const half = 1n << BigInt(shift - 1);
      const rem = mag & ((1n << sh) - 1n);
      if (rem > half || (rem === half && (q & 1n) !== 0n)) q += 1n;
      if (q === 1n << 24n) {
        q >>= 1n;
        top += 1;
      }
    }
    if (top > 127) return neg ? Number.NEGATIVE_INFINITY : Number.POSITIVE_INFINITY;
    const outBits = Number((neg ? 1n << 31n : 0n) | (BigInt(top + 127) << 23n) | (q & 0x7fffffn));
    F64_VIEW.setUint32(0, outBits, false);
    return F64_VIEW.getFloat32(0, false);
  }
  const shift = -149 - e;
  let q: bigint;
  if (shift <= 0) {
    q = mag << BigInt(-shift);
  } else if (shift > bits + 1) {
    return neg ? -0 : 0;
  } else {
    const sh = BigInt(shift);
    q = mag >> sh;
    const half = 1n << BigInt(shift - 1);
    const rem = mag & ((1n << sh) - 1n);
    if (rem > half || (rem === half && (q & 1n) !== 0n)) q += 1n;
  }
  const outBits = Number((neg ? 1n << 31n : 0n) | q);
  F64_VIEW.setUint32(0, outBits, false);
  return F64_VIEW.getFloat32(0, false);
}

export function $mathFma(a: number, b: number, c: number): number {
  if (!Number.isFinite(a) || !Number.isFinite(b) || !Number.isFinite(c) || a === 0 || b === 0) {
    return a * b + c;
  }
  const ua = unpackF64Exact(a);
  const ub = unpackF64Exact(b);
  const pM = ua.m * ub.m;
  const pE = ua.e + ub.e;
  if (c === 0) return packExactF64(pM, pE);
  const uc = unpackF64Exact(c);
  const minE = Math.min(pE, uc.e);
  const sumM = (pM << BigInt(pE - minE)) + (uc.m << BigInt(uc.e - minE));
  return packExactF64(sumM, minE);
}

export function $mathFmaF32(a: number, b: number, c: number): number {
  const fa = Math.fround(a);
  const fb = Math.fround(b);
  const fc = Math.fround(c);
  if (
    !Number.isFinite(fa) ||
    !Number.isFinite(fb) ||
    !Number.isFinite(fc) ||
    fa === 0 ||
    fb === 0
  ) {
    return Math.fround(fa * fb + fc);
  }
  const ua = unpackF64Exact(fa);
  const ub = unpackF64Exact(fb);
  const pM = ua.m * ub.m;
  const pE = ua.e + ub.e;
  if (fc === 0) return packExactF32(pM, pE);
  const uc = unpackF64Exact(fc);
  const minE = Math.min(pE, uc.e);
  const sumM = (pM << BigInt(pE - minE)) + (uc.m << BigInt(uc.e - minE));
  return packExactF32(sumM, minE);
}

const STRICT_F64_RE = /^[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?$/;

export function $parseF64(strVal: RilValue): RilSum {
  const unwrapped = $unwrapDraft(strVal);
  if (!$isRilObj(unwrapped) || unwrapped.k !== K_STR) return $NONE;
  if (!STRICT_F64_RE.test(unwrapped.s)) return $NONE;
  const n = Number(unwrapped.s);
  return Number.isFinite(n) ? $some(n) : $NONE;
}

// @ril-end-section

// @ril-section: STR_BYTES
export function $encodeUtf8(strVal: RilValue): RilBytes {
  const unwrapped = $unwrapDraft(strVal) as RilStr;
  return $mkBytes(UTF8_ENCODER.encode(unwrapped.s));
}

export function $decodeUtf8(bytesVal: RilValue): RilSum {
  try {
    const unwrapped = $unwrapDraft(bytesVal) as RilBytes;
    return $some($mkStr(UTF8_DECODER.decode(unwrapped.b)));
  } catch {
    return $NONE;
  }
}

// @ril-end-section

export function $intShl(rt: RilRuntimeBase, a: bigint, b: bigint): bigint {
  if (b < 0n) {
    rt.raise("negative shift count");
    return 0n;
  }
  if (b > 65536n) {
    rt.raise("left shift count exceeds maximum of 65536 bits");
    return 0n;
  }
  return a << b;
}

export function $intShr(rt: RilRuntimeBase, a: bigint, b: bigint): bigint {
  if (b < 0n) {
    rt.raise("negative shift count");
    return 0n;
  }
  if (b > 1000000n) {
    return a < 0n ? -1n : 0n;
  }
  return a >> b;
}

export function $intDiv(rt: RilRuntimeBase, a: bigint, b: bigint): bigint {
  if (b === 0n) {
    rt.raise("integer division by zero");
    return 0n;
  }
  return a / b;
}

export function $intRem(rt: RilRuntimeBase, a: bigint, b: bigint): bigint {
  if (b === 0n) {
    rt.raise("integer division by zero");
    return 0n;
  }
  return a % b;
}
