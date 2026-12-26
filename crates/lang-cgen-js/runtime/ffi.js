// @ril/runtime/ffi — Schema-directed Revocable Validating Proxies, Undo-Log `mut` transactions,
// persistent live `^mut` proxies, revocable `inFlight`-locked callbacks, `pendingUnwind` protection,
// single-pass materialize-then-validate, and DFS cycle rejection for immutable ADTs.
import { $eq, $err, $isRilObj, $mkArr, $mkBytes, $mkHandle, $mkMap, $mkRec, $mkStr, $mkSum, $mkTup, $NONE, $ok, $some, $UNIT, $unwrapDraft, K_ARR, K_HANDLE, K_MAP, K_REC, K_STR, TAG_NONE, TAG_OK, } from "./values.js";
import { createFiber, registerOps, runAsync, runSync, UNWIND_NONE, } from "./vm_core.js";
const ENV_GLOBAL = globalThis;
const FFI_TRACE = ENV_GLOBAL.process?.env?.["RIL_FFI_TRACE"] === "1";
const PROXY_META = new WeakMap();
const TRANSFERRED_BYTES = new WeakMap();
const AB_TRANSFER = typeof ArrayBuffer.prototype.transfer === "function"
    ? ArrayBuffer.prototype
        .transfer
    : undefined;
const AB_DETACHED_GET = Object.getOwnPropertyDescriptor(ArrayBuffer.prototype, "detached")?.get;
const AB_BYTE_LENGTH_GET = Object.getOwnPropertyDescriptor(ArrayBuffer.prototype, "byteLength")?.get;
const TA_PROTO = Object.getPrototypeOf(Uint8Array.prototype);
const TA_BUFFER_GET = TA_PROTO
    ? Object.getOwnPropertyDescriptor(TA_PROTO, "buffer")?.get
    : undefined;
const TA_OFFSET_GET = TA_PROTO
    ? Object.getOwnPropertyDescriptor(TA_PROTO, "byteOffset")?.get
    : undefined;
const TA_LENGTH_GET = TA_PROTO
    ? Object.getOwnPropertyDescriptor(TA_PROTO, "byteLength")?.get
    : undefined;
const SAB_CTOR = typeof SharedArrayBuffer === "function" ? SharedArrayBuffer : undefined;
export function transferBytes(u8) {
    if (!(u8 instanceof Uint8Array)) {
        throw new TypeError("transferBytes expects a Uint8Array");
    }
    const buf = TA_BUFFER_GET ? TA_BUFFER_GET.call(u8) : u8.buffer;
    const byteOffset = TA_OFFSET_GET ? TA_OFFSET_GET.call(u8) : u8.byteOffset;
    const byteLength = TA_LENGTH_GET ? TA_LENGTH_GET.call(u8) : u8.byteLength;
    const isShared = SAB_CTOR !== undefined && buf instanceof SAB_CTOR;
    if (!isShared && AB_DETACHED_GET && AB_DETACHED_GET.call(buf)) {
        throw new TypeError("transferBytes cannot transfer an already detached ArrayBuffer");
    }
    let owned;
    const bufByteLength = !isShared && AB_BYTE_LENGTH_GET ? AB_BYTE_LENGTH_GET.call(buf) : buf.byteLength;
    if (!isShared && AB_TRANSFER !== undefined && byteOffset === 0 && byteLength === bufByteLength) {
        try {
            const moved = AB_TRANSFER.call(buf);
            owned = new Uint8Array(moved);
        }
        catch {
            // Non-transferable backing store (e.g. WebAssembly.Memory): fall back to safe copy.
            owned = new Uint8Array(u8);
        }
    }
    else {
        // SharedArrayBuffer, subarray / Node 8KB Buffer slab pool, or pre-ES2024 engine: copy safely.
        owned = new Uint8Array(u8);
    }
    const token = Object.freeze({ __rilTransferredBytes: true });
    TRANSFERRED_BYTES.set(token, owned);
    return token;
}
const FIBER_PENDING_UNWIND = new WeakMap();
function currentPendingBox(rt) {
    const stack = FIBER_PENDING_UNWIND.get(rt.activeFiber);
    return stack && stack.length > 0 ? stack[stack.length - 1] : undefined;
}
function pushPendingBox(rt) {
    const box = { pending: null };
    let stack = FIBER_PENDING_UNWIND.get(rt.activeFiber);
    if (!stack) {
        stack = [];
        FIBER_PENDING_UNWIND.set(rt.activeFiber, stack);
    }
    stack.push(box);
    return box;
}
function popPendingBox(rt) {
    const stack = FIBER_PENDING_UNWIND.get(rt.activeFiber);
    if (stack)
        stack.pop();
}
function findOrRegisterTag(rt, name) {
    let id = rt.tagNames.indexOf(name);
    if (id < 0) {
        id = rt.tagNames.length;
        rt.tagNames.push(name);
    }
    return id;
}
function findOrRegisterShape(rt, fieldNames) {
    for (let i = 0; i < rt.recordShapes.length; i++) {
        const s = rt.recordShapes[i];
        if (s.length === fieldNames.length && s.every(([n], idx) => n === fieldNames[idx])) {
            return i;
        }
    }
    const id = rt.recordShapes.length;
    rt.recordShapes.push(fieldNames.map((n) => [n, false]));
    return id;
}
function mkHostThrow(rt, err) {
    const errObj = err !== null && typeof err === "object" ? err : null;
    const name = typeof errObj?.["name"] === "string" ? errObj["name"] : "Error";
    const message = typeof errObj?.["message"] === "string" ? errObj["message"] : String(err);
    const tagId = findOrRegisterTag(rt, "HostThrow");
    const shapeId = findOrRegisterShape(rt, ["message", "name"]);
    const rec = $mkRec(shapeId, [$mkStr(message), $mkStr(name)]);
    return $mkSum(tagId, [rec]);
}
function mkTypeMismatch(rt, path, expected, actual) {
    const tagId = findOrRegisterTag(rt, "TypeMismatch");
    const shapeId = findOrRegisterShape(rt, ["actual", "expected", "path"]);
    const rec = $mkRec(shapeId, [$mkStr(String(actual)), $mkStr(expected), $mkStr(path)]);
    return $mkSum(tagId, [rec]);
}
function failVal(path, expected, actual) {
    return { ok: false, path, expected, actual: describeActual(actual) };
}
function describeActual(v) {
    if (v === null)
        return "null";
    if (v === undefined)
        return "undefined";
    if (typeof v === "string")
        return JSON.stringify(v);
    if (typeof v === "bigint")
        return `${v}n`;
    if (typeof v === "number" || typeof v === "boolean")
        return String(v);
    if (Array.isArray(v))
        return `Array(${v.length})`;
    return typeof v;
}
function bufferScalarInfo(scalar) {
    switch (scalar) {
        case "u8":
            return {
                name: "Uint8Array",
                elemSize: 1,
                elemKind: 0,
                check: (v) => v instanceof Uint8Array,
            };
        case "i8":
            return {
                name: "Int8Array",
                elemSize: 1,
                elemKind: 1,
                check: (v) => v instanceof Int8Array,
            };
        case "u16":
            return {
                name: "Uint16Array",
                elemSize: 2,
                elemKind: 0,
                check: (v) => v instanceof Uint16Array,
            };
        case "i16":
            return {
                name: "Int16Array",
                elemSize: 2,
                elemKind: 1,
                check: (v) => v instanceof Int16Array,
            };
        case "u32":
            return {
                name: "Uint32Array",
                elemSize: 4,
                elemKind: 0,
                check: (v) => v instanceof Uint32Array,
            };
        case "i32":
            return {
                name: "Int32Array",
                elemSize: 4,
                elemKind: 1,
                check: (v) => v instanceof Int32Array,
            };
        case "u64":
            return {
                name: "BigUint64Array",
                elemSize: 8,
                elemKind: 4,
                check: (v) => v instanceof BigUint64Array,
            };
        case "i64":
            return {
                name: "BigInt64Array",
                elemSize: 8,
                elemKind: 5,
                check: (v) => v instanceof BigInt64Array,
            };
        case "f32":
            return {
                name: "Float32Array",
                elemSize: 4,
                elemKind: 6,
                check: (v) => v instanceof Float32Array,
            };
        case "f64":
            return {
                name: "Float64Array",
                elemSize: 8,
                elemKind: 2,
                check: (v) => v instanceof Float64Array,
            };
        default:
            return null;
    }
}
// --- Single-pass JS -> Ril materialization + validation (defeats TOCTOU & immutable ADT cycles) ---
export function $ffiMaterialize(rt, raw, schema, path = "$", active = new Set(), tempBufHandles = null) {
    if (!schema || schema.kind === "any")
        return { ok: true, val: raw };
    switch (schema.kind) {
        case "unit":
            return raw === undefined || raw === null
                ? { ok: true, val: $UNIT }
                : failVal(path, "()", raw);
        case "bool":
            return typeof raw === "boolean" ? { ok: true, val: raw } : failVal(path, "bool", raw);
        case "int": {
            let n;
            if (typeof raw === "bigint") {
                n = raw;
            }
            else if (typeof raw === "number" && Number.isSafeInteger(raw)) {
                n = BigInt(Object.is(raw, -0) ? 0 : raw);
            }
            else {
                return failVal(path, "int", raw);
            }
            if (schema.min !== null && n < BigInt(schema.min)) {
                return failVal(path, `int >= ${schema.min}`, raw);
            }
            if (schema.max !== null && n > BigInt(schema.max)) {
                return failVal(path, `int <= ${schema.max}`, raw);
            }
            return { ok: true, val: n };
        }
        case "f64": {
            if (typeof raw !== "number")
                return failVal(path, "f64", raw);
            if (schema.nonNan && Number.isNaN(raw))
                return failVal(path, "f64 |> NonNaN", raw);
            if (schema.finite && !Number.isFinite(raw))
                return failVal(path, "f64 |> Finite", raw);
            if (schema.min !== null && raw < schema.min) {
                return failVal(path, `f64 >= ${schema.min}`, raw);
            }
            if (schema.max !== null && raw > schema.max) {
                return failVal(path, `f64 <= ${schema.max}`, raw);
            }
            return { ok: true, val: raw };
        }
        case "str": {
            if (typeof raw !== "string")
                return failVal(path, "str", raw);
            if (typeof raw.isWellFormed === "function" && !raw.isWellFormed()) {
                return failVal(path, "valid UTF-8 str", "ill-formed UTF-16 string");
            }
            return { ok: true, val: $mkStr(raw) };
        }
        case "bytes": {
            if (raw !== null && typeof raw === "object") {
                const transferred = TRANSFERRED_BYTES.get(raw);
                if (transferred !== undefined) {
                    TRANSFERRED_BYTES.delete(raw);
                    return { ok: true, val: $mkBytes(transferred) };
                }
            }
            if (!(raw instanceof Uint8Array))
                return failVal(path, "bytes (Uint8Array)", raw);
            return { ok: true, val: $mkBytes(new Uint8Array(raw)) };
        }
        case "handle": {
            if (raw === null || raw === undefined)
                return failVal(path, schema.name || "Ffi::Handle", raw);
            const meta = typeof raw === "object" ? PROXY_META.get(raw) : undefined;
            if (meta && meta.rilObj.k === K_HANDLE)
                return { ok: true, val: meta.rilObj };
            return { ok: true, val: $mkHandle(raw) };
        }
        case "opaque": {
            const meta = raw !== null && typeof raw === "object" ? PROXY_META.get(raw) : undefined;
            if (meta)
                return { ok: true, val: meta.rilObj };
            return failVal(path, schema.name || "opaque Ril value", raw);
        }
        case "buffer": {
            const info = bufferScalarInfo(schema.elemKind);
            if (!info?.check(raw)) {
                return failVal(path, info ? info.name : "TypedArray", raw);
            }
            const ab = raw.buffer;
            const isShared = SAB_CTOR !== undefined && ab instanceof SAB_CTOR;
            if (!isShared && AB_DETACHED_GET && AB_DETACHED_GET.call(ab)) {
                return failVal(path, `non-detached ${info.name}`, "detached TypedArray");
            }
            const entry = {
                elemSize: info.elemSize,
                elemKind: info.elemKind,
                len: raw.length,
                typed: raw,
                values: null,
                recordWords: 0,
            };
            const id = rt.nextSyncId++;
            rt.sysBufs.set(id, entry);
            if (tempBufHandles)
                tempBufHandles.push(id);
            return { ok: true, val: BigInt(id) };
        }
        case "litUnion": {
            for (const lit of schema.lits) {
                if (lit.t === "str" && raw === lit.v)
                    return { ok: true, val: $mkStr(raw) };
                if (lit.t === "bool" && raw === lit.v)
                    return { ok: true, val: raw };
                if (lit.t === "int" && (raw === lit.v || raw === BigInt(lit.v))) {
                    return { ok: true, val: BigInt(lit.v) };
                }
            }
            return failVal(path, schema.lits.map((l) => JSON.stringify(l.v)).join(" | "), raw);
        }
        case "option": {
            if (schema.flattenNull) {
                if (raw === null || raw === undefined)
                    return { ok: true, val: $NONE };
                const inner = $ffiMaterialize(rt, raw, schema.inner, path, active);
                return inner.ok ? { ok: true, val: $some(inner.val) } : inner;
            }
            const obj = raw !== null && typeof raw === "object" ? raw : null;
            if (obj?.["tag"] === "None")
                return { ok: true, val: $NONE };
            if (obj?.["tag"] === "Some") {
                const inner = $ffiMaterialize(rt, obj["value"], schema.inner, `${path}.value`, active);
                return inner.ok ? { ok: true, val: $some(inner.val) } : inner;
            }
            return failVal(path, "Option", raw);
        }
        case "result": {
            if (schema.isFfiError) {
                const okv = $ffiMaterialize(rt, raw, schema.ok, path, active);
                return okv.ok ? { ok: true, val: $ok(okv.val) } : okv;
            }
            const obj = raw !== null && typeof raw === "object" ? raw : null;
            if (obj?.["ok"] === true) {
                const okv = $ffiMaterialize(rt, obj["value"], schema.ok, `${path}.value`, active);
                return okv.ok ? { ok: true, val: $ok(okv.val) } : okv;
            }
            if (obj?.["ok"] === false) {
                const errv = $ffiMaterialize(rt, obj["error"], schema.err, `${path}.error`, active);
                return errv.ok ? { ok: true, val: $err(errv.val) } : errv;
            }
            return failVal(path, "Result", raw);
        }
        case "array": {
            if (!Array.isArray(raw))
                return failVal(path, "array", raw);
            if (schema.fixedLen !== null && raw.length !== schema.fixedLen) {
                return failVal(path, `[${schema.fixedLen}]`, `Array(${raw.length})`);
            }
            const elems = new Array(raw.length);
            for (let i = 0; i < raw.length; i++) {
                if (!(i in raw))
                    return failVal(`${path}[${i}]`, "dense element", "hole");
                const item = $ffiMaterialize(rt, raw[i], schema.elem, `${path}[${i}]`, active);
                if (!item.ok)
                    return item;
                elems[i] = item.val;
            }
            return { ok: true, val: $mkArr(elems) };
        }
        case "tuple": {
            if (!Array.isArray(raw) || raw.length !== schema.elems.length) {
                return failVal(path, `tuple(${schema.elems.length})`, raw);
            }
            const elems = new Array(raw.length);
            for (let i = 0; i < raw.length; i++) {
                const item = $ffiMaterialize(rt, raw[i], schema.elems[i], `${path}.${i}`, active);
                if (!item.ok)
                    return item;
                elems[i] = item.val;
            }
            return { ok: true, val: $mkTup(elems) };
        }
        case "map": {
            const entries = [];
            if (raw instanceof Map) {
                for (const [k, v] of raw.entries()) {
                    const mk = $ffiMaterialize(rt, k, schema.key, `${path}<key>`, active);
                    if (!mk.ok)
                        return mk;
                    const mv = $ffiMaterialize(rt, v, schema.val, `${path}[${String(k)}]`, active);
                    if (!mv.ok)
                        return mv;
                    entries.push([mk.val, mv.val]);
                }
                return { ok: true, val: $mkMap(entries) };
            }
            if (raw !== null && typeof raw === "object" && !Array.isArray(raw)) {
                const rec = raw;
                for (const k of Object.keys(rec)) {
                    if (k === "__proto__" || k === "constructor" || k === "prototype")
                        continue;
                    const mk = $ffiMaterialize(rt, k, schema.key, `${path}<key>`, active);
                    if (!mk.ok)
                        return mk;
                    const mv = $ffiMaterialize(rt, rec[k], schema.val, `${path}.${k}`, active);
                    if (!mv.ok)
                        return mv;
                    entries.push([mk.val, mv.val]);
                }
                return { ok: true, val: $mkMap(entries) };
            }
            return failVal(path, "Map", raw);
        }
        case "record": {
            if (raw === null || typeof raw !== "object" || Array.isArray(raw)) {
                return failVal(path, schema.name ?? "record", raw);
            }
            if (schema.acyclic && active.has(raw)) {
                return failVal(path, `acyclic ${schema.name ?? "record"}`, "cyclic object");
            }
            const rec = raw;
            active.add(raw);
            const fields = new Array(schema.fields.length);
            for (let i = 0; i < schema.fields.length; i++) {
                const f = schema.fields[i];
                const fv = $ffiMaterialize(rt, rec[f.name], f.schema, `${path}.${f.name}`, active);
                if (!fv.ok) {
                    active.delete(raw);
                    return fv;
                }
                fields[i] = fv.val;
            }
            active.delete(raw);
            return { ok: true, val: $mkRec(schema.shapeId, fields) };
        }
        case "sum": {
            if (raw === null || typeof raw !== "object")
                return failVal(path, schema.name || "sum", raw);
            if (schema.acyclic && active.has(raw)) {
                return failVal(path, `acyclic ${schema.name || "sum"}`, "cyclic object");
            }
            const obj = raw;
            const variant = schema.variants.find((v) => v.tag === obj["tag"]);
            if (!variant) {
                return failVal(`${path}.tag`, schema.variants.map((v) => v.tag).join(" | "), obj["tag"]);
            }
            active.add(raw);
            const payloads = [];
            if (variant.payloads.length === 1) {
                const pv = $ffiMaterialize(rt, obj["value"], variant.payloads[0], `${path}.value`, active);
                if (!pv.ok) {
                    active.delete(raw);
                    return pv;
                }
                payloads.push(pv.val);
            }
            else if (variant.payloads.length > 1) {
                const rawPayloads = obj["value"];
                if (!Array.isArray(rawPayloads) || rawPayloads.length !== variant.payloads.length) {
                    active.delete(raw);
                    return failVal(`${path}.value`, `tuple(${variant.payloads.length})`, rawPayloads);
                }
                for (let i = 0; i < variant.payloads.length; i++) {
                    const pv = $ffiMaterialize(rt, rawPayloads[i], variant.payloads[i], `${path}.value[${i}]`, active);
                    if (!pv.ok) {
                        active.delete(raw);
                        return pv;
                    }
                    payloads.push(pv.val);
                }
            }
            active.delete(raw);
            return { ok: true, val: $mkSum(variant.tagId, payloads) };
        }
        default:
            return { ok: true, val: raw };
    }
}
// --- Outbound Ril -> JS encoding & Revocable Validating Proxies ---
function snapshotUndo(val, undoLog) {
    val = $unwrapDraft(val);
    if (!$isRilObj(val) || undoLog.has(val))
        return;
    if (val.k === K_ARR) {
        undoLog.set(val, { k: K_ARR, e: val.e.slice() });
        for (const elem of val.e)
            snapshotUndo(elem, undoLog);
    }
    else if (val.k === K_REC) {
        undoLog.set(val, { k: K_REC, f: val.f.slice() });
        for (const f of val.f)
            snapshotUndo(f, undoLog);
    }
    else if (val.k === K_MAP) {
        undoLog.set(val, {
            k: K_MAP,
            e: val.e.map(([k, v]) => [k, v]),
        });
        for (const [, v] of val.e)
            snapshotUndo(v, undoLog);
    }
}
function rollbackUndo(undoLog) {
    for (const [obj, snap] of undoLog.entries()) {
        if (snap.k === K_ARR && obj.k === K_ARR)
            obj.e = snap.e;
        else if (snap.k === K_REC && obj.k === K_REC)
            obj.f = snap.f;
        else if (snap.k === K_MAP && obj.k === K_MAP)
            obj.e = snap.e;
    }
}
export function $ffiEncode(rt, val, schema, mode, revokers, undoLog, callCache) {
    val = $unwrapDraft(val);
    if (!schema || schema.kind === "any")
        return val;
    switch (schema.kind) {
        case "unit":
            return undefined;
        case "bool":
        case "f64":
            return val;
        case "int":
            return schema.safeJsNumber ? Number(val) : val;
        case "str":
            return val.s;
        case "bytes":
            return new Uint8Array(val.b);
        case "handle":
            return val.ref;
        case "opaque": {
            const box = Object.freeze({ __rilOpaque: schema.name });
            PROXY_META.set(box, { rilObj: val, mode, schema });
            return box;
        }
        case "buffer": {
            const entry = rt.sysBufs?.get(Number(val));
            if (!entry?.typed) {
                const box = Object.freeze({ __rilOpaque: "Sys::Buffer" });
                PROXY_META.set(box, { rilObj: val, mode, schema });
                return box;
            }
            if (mode === "mut") {
                // Zero-copy direct TypedArray! On call exit (success or error), reclaim the backing
                // ArrayBuffer via ArrayBuffer.prototype.transfer() so any escaped JS alias is detached.
                const view = entry.typed;
                const Ctor = view.constructor;
                if (revokers) {
                    revokers.push(() => {
                        const ab = view.buffer;
                        const isShared = SAB_CTOR !== undefined && ab instanceof SAB_CTOR;
                        if (!isShared &&
                            AB_TRANSFER !== undefined &&
                            !AB_DETACHED_GET?.call(ab)) {
                            try {
                                const moved = AB_TRANSFER.call(ab);
                                entry.typed = new Ctor(moved);
                            }
                            catch {
                                entry.typed = new Ctor(view.slice().buffer);
                            }
                        }
                        else if (!isShared && AB_DETACHED_GET && AB_DETACHED_GET.call(ab)) {
                            entry.typed = new Ctor(new ArrayBuffer(entry.len * entry.elemSize));
                        }
                    });
                }
                return view;
            }
            // `ref` / `plain`: immutable snapshot TypedArray (real ArrayBufferView compatible with WebGL/Node)
            // that is also detached on call exit so escaped aliases cannot linger.
            const snap = entry.typed.slice();
            if (revokers && AB_TRANSFER !== undefined) {
                revokers.push(() => {
                    const ab = snap.buffer;
                    if (!AB_DETACHED_GET?.call(ab)) {
                        try {
                            AB_TRANSFER.call(ab);
                        }
                        catch {
                            // Ignore non-transferable buffer.
                        }
                    }
                });
            }
            return snap;
        }
        case "litUnion":
            return $isRilObj(val) && val.k === K_STR
                ? val.s
                : typeof val === "bigint"
                    ? Number(val)
                    : val;
        case "option": {
            const sum = val;
            if (sum.tag === TAG_NONE)
                return schema.flattenNull ? null : Object.freeze({ tag: "None" });
            const inner = $ffiEncode(rt, sum.f[0], schema.inner, mode, revokers, undoLog, callCache);
            return schema.flattenNull ? inner : Object.freeze({ tag: "Some", value: inner });
        }
        case "result": {
            const sum = val;
            if (sum.tag === TAG_OK) {
                return Object.freeze({
                    ok: true,
                    value: $ffiEncode(rt, sum.f[0], schema.ok, mode, revokers, undoLog, callCache),
                });
            }
            return Object.freeze({
                ok: false,
                error: $ffiEncode(rt, sum.f[0], schema.err, mode, revokers, undoLog, callCache),
            });
        }
        case "tuple": {
            const tup = val;
            const arr = tup.f.map((el, i) => $ffiEncode(rt, el, schema.elems[i], mode === "plain" ? "plain" : mode, revokers, undoLog, callCache));
            return Object.freeze(arr);
        }
        case "sum": {
            const sum = val;
            const v = schema.variants.find((item) => item.tagId === sum.tag);
            const tagName = v ? v.tag : (rt.tagNames[sum.tag] ?? `Tag#${sum.tag}`);
            if (sum.f.length === 0)
                return Object.freeze({ tag: tagName });
            if (sum.f.length === 1) {
                return Object.freeze({
                    tag: tagName,
                    value: $ffiEncode(rt, sum.f[0], v ? v.payloads[0] : { kind: "any" }, mode, revokers, undoLog, callCache),
                });
            }
            return Object.freeze({
                tag: tagName,
                value: Object.freeze(sum.f.map((el, i) => $ffiEncode(rt, el, v ? v.payloads[i] : { kind: "any" }, mode, revokers, undoLog, callCache))),
            });
        }
        case "array":
            return makeArrayProxy(rt, val, schema, mode, revokers, undoLog, callCache);
        case "record":
            return makeRecordProxy(rt, val, schema, mode, revokers, undoLog, callCache);
        case "map":
            return makeMapProxy(rt, val, schema, mode, revokers, undoLog, callCache);
        case "callable":
            return makeCallbackGuard(rt, val, schema, mode, revokers);
        default:
            return val;
    }
}
function makeArrayProxy(rt, rilArr, schema, mode, revokers, undoLog, callCache) {
    if (mode === "plain") {
        const out = rilArr.e.map((el) => $ffiEncode(rt, el, schema.elem, "plain", revokers, undoLog, callCache));
        return Object.freeze(out);
    }
    if (mode === "mut" && undoLog)
        snapshotUndo(rilArr, undoLog);
    const writable = mode === "mut" || mode === "shared";
    const cacheKey = mode === "shared" ? rt.sharedProxies : callCache;
    if (cacheKey?.has(rilArr))
        return cacheKey.get(rilArr);
    const shadow = [];
    const checkElem = (raw, idx) => {
        if (schema.elemMode === "mut" &&
            raw !== null &&
            typeof raw === "object" &&
            PROXY_META.has(raw)) {
            throw new TypeError(`Ril [mut] array forbids aliasing an existing proxy at [${idx}]`);
        }
        const res = $ffiMaterialize(rt, raw, schema.elem, `$[${idx}]`);
        if (!res.ok) {
            throw new TypeError(`Ril array element mismatch at ${res.path}: expected ${res.expected}, got ${res.actual}`);
        }
        return res.val;
    };
    let proxyRef = shadow;
    const handler = {
        get(_target, prop) {
            if (prop === "length")
                return rilArr.e.length;
            if (prop === Symbol.iterator) {
                return function* () {
                    for (let i = 0; i < rilArr.e.length; i++) {
                        yield $ffiEncode(rt, rilArr.e[i], schema.elem, writable ? schema.elemMode : mode, revokers, undoLog, callCache);
                    }
                };
            }
            if (prop === "toJSON") {
                return () => rilArr.e.map((el) => $ffiEncode(rt, el, schema.elem, "plain", revokers, undoLog, callCache));
            }
            if (prop === "push") {
                return (...items) => {
                    if (!writable)
                        throw new TypeError("Cannot mutate read-only Ril array");
                    if (schema.fixedLen !== null) {
                        throw new TypeError(`Cannot resize fixed-length Ril array [${schema.fixedLen}]`);
                    }
                    const validated = items.map((it, k) => checkElem(it, rilArr.e.length + k));
                    rilArr.e.push(...validated);
                    return rilArr.e.length;
                };
            }
            if (prop === "pop") {
                return () => {
                    if (!writable)
                        throw new TypeError("Cannot mutate read-only Ril array");
                    if (schema.fixedLen !== null) {
                        throw new TypeError(`Cannot resize fixed-length Ril array [${schema.fixedLen}]`);
                    }
                    if (rilArr.e.length === 0)
                        return undefined;
                    return $ffiEncode(rt, rilArr.e.pop(), schema.elem, "plain", revokers, undoLog, callCache);
                };
            }
            if (prop === "splice") {
                return (start, deleteCount, ...items) => {
                    if (!writable)
                        throw new TypeError("Cannot mutate read-only Ril array");
                    const s = Math.max(0, Math.min(rilArr.e.length, start < 0 ? rilArr.e.length + start : start));
                    const del = deleteCount === undefined
                        ? rilArr.e.length - s
                        : Math.max(0, Math.min(rilArr.e.length - s, deleteCount));
                    if (schema.fixedLen !== null && items.length !== del) {
                        throw new TypeError(`Cannot resize fixed-length Ril array [${schema.fixedLen}]`);
                    }
                    const validated = items.map((it, k) => checkElem(it, s + k));
                    const removed = rilArr.e.splice(s, del, ...validated);
                    return removed.map((el) => $ffiEncode(rt, el, schema.elem, "plain", revokers, undoLog, callCache));
                };
            }
            if (typeof prop === "string" && /^\d+$/.test(prop)) {
                const i = Number(prop);
                if (i < 0 || i >= rilArr.e.length)
                    return undefined;
                const elemMode = writable ? schema.elemMode : mode;
                return $ffiEncode(rt, rilArr.e[i], schema.elem, elemMode, revokers, undoLog, callCache);
            }
            const protoVal = Array.prototype[prop];
            return typeof protoVal === "function" ? protoVal.bind(proxyRef) : protoVal;
        },
        set(_target, prop, val) {
            if (!writable)
                throw new TypeError("Cannot mutate read-only Ril array");
            if (prop === "length") {
                if (schema.fixedLen !== null && val !== schema.fixedLen) {
                    throw new TypeError(`Cannot resize fixed-length Ril array [${schema.fixedLen}]`);
                }
                if (typeof val !== "number" || !Number.isInteger(val) || val < 0 || val > rilArr.e.length) {
                    throw new TypeError("Cannot create sparse holes in Ril array");
                }
                rilArr.e.length = val;
                return true;
            }
            if (typeof prop === "string" && /^\d+$/.test(prop)) {
                const i = Number(prop);
                if (i > rilArr.e.length) {
                    throw new TypeError("Sparse array assignment prohibited on Ril array");
                }
                if (i === rilArr.e.length && schema.fixedLen !== null) {
                    throw new TypeError(`Cannot resize fixed-length Ril array [${schema.fixedLen}]`);
                }
                rilArr.e[i] = checkElem(val, i);
                return true;
            }
            throw new TypeError(`Invalid property '${String(prop)}' on Ril array`);
        },
        deleteProperty(_target, prop) {
            if (!writable)
                throw new TypeError("Cannot delete on read-only Ril array");
            if (typeof prop === "string" && /^\d+$/.test(prop) && Number(prop) === rilArr.e.length - 1) {
                if (schema.fixedLen !== null) {
                    throw new TypeError(`Cannot resize fixed-length Ril array [${schema.fixedLen}]`);
                }
                rilArr.e.pop();
                return true;
            }
            throw new TypeError("Cannot create sparse hole via delete on Ril array");
        },
        ownKeys() {
            const keys = [];
            for (let i = 0; i < rilArr.e.length; i++)
                keys.push(String(i));
            keys.push("length");
            return keys;
        },
        getOwnPropertyDescriptor(_target, prop) {
            if (prop === "length") {
                return { value: rilArr.e.length, writable: true, enumerable: false, configurable: false };
            }
            if (typeof prop === "string" && /^\d+$/.test(prop)) {
                const i = Number(prop);
                if (i >= 0 && i < rilArr.e.length) {
                    return {
                        value: $ffiEncode(rt, rilArr.e[i], schema.elem, writable ? schema.elemMode : mode, revokers, undoLog, callCache),
                        writable,
                        enumerable: true,
                        configurable: true,
                    };
                }
            }
            return undefined;
        },
        defineProperty() {
            throw new TypeError("Object.defineProperty is prohibited on Ril array proxy");
        },
        setPrototypeOf() {
            throw new TypeError("Object.setPrototypeOf is prohibited on Ril array proxy");
        },
    };
    if (mode === "shared") {
        proxyRef = new Proxy(shadow, handler);
    }
    else {
        const rev = Proxy.revocable(shadow, handler);
        proxyRef = rev.proxy;
        if (revokers)
            revokers.push(rev.revoke);
    }
    PROXY_META.set(proxyRef, { rilObj: rilArr, mode, schema });
    if (cacheKey)
        cacheKey.set(rilArr, proxyRef);
    return proxyRef;
}
function makeRecordProxy(rt, rilRec, schema, mode, revokers, undoLog, callCache) {
    if (mode === "plain") {
        const out = {};
        for (let i = 0; i < schema.fields.length; i++) {
            const f = schema.fields[i];
            out[f.name] = $ffiEncode(rt, rilRec.f[i], f.schema, "plain", revokers, undoLog, callCache);
        }
        return Object.freeze(out);
    }
    if (mode === "mut" && undoLog)
        snapshotUndo(rilRec, undoLog);
    const writable = mode === "mut" || mode === "shared";
    const cacheKey = mode === "shared" ? rt.sharedProxies : callCache;
    if (cacheKey?.has(rilRec))
        return cacheKey.get(rilRec);
    const fieldIndex = new Map();
    for (let i = 0; i < schema.fields.length; i++)
        fieldIndex.set(schema.fields[i].name, i);
    const shadow = Object.create(null);
    const handler = {
        get(_target, prop) {
            if (prop === "toJSON") {
                return () => {
                    const o = {};
                    for (let i = 0; i < schema.fields.length; i++) {
                        const f = schema.fields[i];
                        o[f.name] = $ffiEncode(rt, rilRec.f[i], f.schema, "plain", revokers, undoLog, callCache);
                    }
                    return o;
                };
            }
            if (typeof prop !== "string")
                return undefined;
            const idx = fieldIndex.get(prop);
            if (idx === undefined)
                return undefined;
            const f = schema.fields[idx];
            const fieldMode = !writable ? (mode === "ref" ? "ref" : "plain") : f.mode;
            return $ffiEncode(rt, rilRec.f[idx], f.schema, fieldMode, revokers, undoLog, callCache);
        },
        set(_target, prop, val) {
            if (!writable) {
                throw new TypeError(`Cannot write field '${String(prop)}' on read-only Ril record`);
            }
            if (typeof prop !== "string") {
                throw new TypeError(`Ril record has no field '${String(prop)}'`);
            }
            const idx = fieldIndex.get(prop);
            if (idx === undefined) {
                throw new TypeError(`Ril record has no field '${prop}'`);
            }
            const f = schema.fields[idx];
            if (!f.slotVar) {
                throw new TypeError(`Field '${prop}' is pinned (non-var) and cannot be reassigned`);
            }
            if (f.mode === "mut" && val !== null && typeof val === "object" && PROXY_META.has(val)) {
                throw new TypeError(`Field 'var mut ${prop}' forbids aliasing an existing proxy`);
            }
            const res = $ffiMaterialize(rt, val, f.schema, `$.${prop}`);
            if (!res.ok) {
                throw new TypeError(`Ril field '${prop}' validation failed: expected ${res.expected}, got ${res.actual}`);
            }
            rilRec.f[idx] = res.val;
            return true;
        },
        deleteProperty(_target, prop) {
            throw new TypeError(`Cannot delete field '${String(prop)}' on Ril record`);
        },
        ownKeys() {
            return schema.fields.map((f) => f.name);
        },
        getOwnPropertyDescriptor(_target, prop) {
            if (typeof prop !== "string")
                return undefined;
            const idx = fieldIndex.get(prop);
            if (idx === undefined)
                return undefined;
            const f = schema.fields[idx];
            return {
                value: $ffiEncode(rt, rilRec.f[idx], f.schema, !writable ? mode : f.mode, revokers, undoLog, callCache),
                writable: writable && f.slotVar,
                enumerable: true,
                configurable: true,
            };
        },
        defineProperty() {
            throw new TypeError("Object.defineProperty is prohibited on Ril record proxy");
        },
        setPrototypeOf() {
            throw new TypeError("Object.setPrototypeOf is prohibited on Ril record proxy");
        },
    };
    let proxy;
    if (mode === "shared") {
        proxy = new Proxy(shadow, handler);
    }
    else {
        const rev = Proxy.revocable(shadow, handler);
        proxy = rev.proxy;
        if (revokers)
            revokers.push(rev.revoke);
    }
    PROXY_META.set(proxy, { rilObj: rilRec, mode, schema });
    if (cacheKey)
        cacheKey.set(rilRec, proxy);
    return proxy;
}
function makeMapProxy(rt, rilMap, schema, mode, revokers, undoLog, callCache) {
    if (mode === "mut" && undoLog)
        snapshotUndo(rilMap, undoLog);
    const writable = mode === "mut" || mode === "shared";
    const cacheKey = mode === "shared" ? rt.sharedProxies : callCache;
    if (cacheKey?.has(rilMap))
        return cacheKey.get(rilMap);
    let proxyRef;
    const view = {
        get size() {
            return rilMap.e.length;
        },
        has(rawKey) {
            const k = $ffiMaterialize(rt, rawKey, schema.key, "$<key>");
            return k.ok && rilMap.e.some(([k2]) => $eq(rt, k2, k.val));
        },
        get(rawKey) {
            const k = $ffiMaterialize(rt, rawKey, schema.key, "$<key>");
            if (!k.ok)
                return undefined;
            const found = rilMap.e.find(([k2]) => $eq(rt, k2, k.val));
            return found
                ? $ffiEncode(rt, found[1], schema.val, writable ? schema.valMode : mode, revokers, undoLog, callCache)
                : undefined;
        },
        set(rawKey, rawVal) {
            if (!writable)
                throw new TypeError("Cannot mutate read-only Ril Map");
            const k = $ffiMaterialize(rt, rawKey, schema.key, "$<key>");
            if (!k.ok)
                throw new TypeError(`Ril Map key mismatch: ${k.expected}`);
            const v = $ffiMaterialize(rt, rawVal, schema.val, "$<val>");
            if (!v.ok)
                throw new TypeError(`Ril Map value mismatch: ${v.expected}`);
            for (const entry of rilMap.e) {
                if ($eq(rt, entry[0], k.val)) {
                    entry[1] = v.val;
                    return proxyRef;
                }
            }
            rilMap.e.push([k.val, v.val]);
            return proxyRef;
        },
        delete(rawKey) {
            if (!writable)
                throw new TypeError("Cannot mutate read-only Ril Map");
            const k = $ffiMaterialize(rt, rawKey, schema.key, "$<key>");
            if (!k.ok)
                return false;
            const idx = rilMap.e.findIndex(([k2]) => $eq(rt, k2, k.val));
            if (idx < 0)
                return false;
            rilMap.e.splice(idx, 1);
            return true;
        },
        *[Symbol.iterator]() {
            for (const [k, v] of rilMap.e) {
                yield [
                    $ffiEncode(rt, k, schema.key, "plain", revokers, undoLog, callCache),
                    $ffiEncode(rt, v, schema.val, writable ? schema.valMode : mode, revokers, undoLog, callCache),
                ];
            }
        },
    };
    if (mode === "plain" || mode === "shared") {
        proxyRef = new Proxy(view, {});
    }
    else {
        const rev = Proxy.revocable(view, {});
        proxyRef = rev.proxy;
        if (revokers)
            revokers.push(rev.revoke);
    }
    PROXY_META.set(proxyRef, { rilObj: rilMap, mode, schema });
    if (cacheKey)
        cacheKey.set(rilMap, proxyRef);
    return proxyRef;
}
function makeCallbackGuard(rt, rilClo, schema, mode, revokers) {
    let alive = true;
    let inFlight = false;
    const callScoped = !schema.shared && mode !== "shared";
    if (callScoped && revokers) {
        revokers.push(() => {
            alive = false;
        });
    }
    return (...jsArgs) => {
        if (!alive)
            throw new Error("Ril call-scoped callback escaped its host call");
        if (callScoped && inFlight) {
            throw new TypeError("Re-entrant invocation of exclusive call-scoped Ril callback is prohibited");
        }
        const outerPendingBox = callScoped ? currentPendingBox(rt) : undefined;
        if (outerPendingBox?.pending)
            throw outerPendingBox.pending.err;
        const activeMutIds = new Set();
        const rilArgs = [];
        for (let i = 0; i < schema.params.length; i++) {
            const [pmode, pschema] = schema.params[i];
            const rawArg = jsArgs[i];
            if (pmode === "mut" || pmode === "ref") {
                const meta = rawArg !== null && typeof rawArg === "object" ? PROXY_META.get(rawArg) : undefined;
                if (meta) {
                    if (pmode === "mut" && activeMutIds.has(meta.rilObj)) {
                        throw new TypeError(`Overlapping aliasing of mutable argument #${i} in Ril callback`);
                    }
                    activeMutIds.add(meta.rilObj);
                    rilArgs.push(meta.rilObj);
                    continue;
                }
            }
            const mat = $ffiMaterialize(rt, rawArg, pschema, `cb.arg${i}`);
            if (!mat.ok) {
                throw new TypeError(`Ril callback arg ${i} mismatch: expected ${mat.expected}, got ${mat.actual}`);
            }
            rilArgs.push(mat.val);
        }
        inFlight = true;
        try {
            const subRevokers = [];
            const cbFiber = createFiber();
            if (schema.isAsync) {
                return runAsync(rt, rilClo.fn, rilClo.env, rilArgs, cbFiber).then((ret) => {
                    if (cbFiber.unwindState !== UNWIND_NONE) {
                        throw new Error(cbFiber.panicMessage ?? "Ril async callback unwound");
                    }
                    return $ffiEncode(rt, ret, schema.result, "plain", subRevokers, null, new Map());
                });
            }
            const ret = runSync(rt, rilClo.fn, rilClo.env, rilArgs, cbFiber);
            if (cbFiber.unwindState !== UNWIND_NONE) {
                const err = new Error(cbFiber.panicMessage ?? "Ril callback unwound");
                if (outerPendingBox) {
                    outerPendingBox.pending = {
                        state: cbFiber.unwindState,
                        msg: cbFiber.panicMessage,
                        exitCode: cbFiber.exitCode,
                        err,
                    };
                }
                throw err;
            }
            return $ffiEncode(rt, ret, schema.result, "plain", subRevokers, null, new Map());
        }
        finally {
            inFlight = false;
        }
    };
}
// --- Master FFI Call Wrapper (Strict 4-step exit sequence + FFI trace + Result/panic routing) ---
export function $ffiCall(rt, meta, hostFn, rilArgs) {
    const revokers = [];
    const undoLog = new Map();
    const callCache = new Map();
    const t0 = FFI_TRACE ? Date.now() : 0;
    if (typeof hostFn !== "function") {
        const msg = `missing foreign host function '${meta.symbol}' for ${meta.rilName}`;
        if (meta.returnsFfiError)
            return $err(mkHostThrow(rt, new Error(msg)));
        rt.raise(msg);
        return $UNIT;
    }
    let jsArgs;
    try {
        jsArgs = meta.params.map((p, i) => $ffiEncode(rt, rilArgs[i], p.schema, p.mode, revokers, undoLog, callCache));
    }
    catch (err) {
        for (const rev of revokers)
            rev();
        rollbackUndo(undoLog);
        if (meta.returnsFfiError)
            return $err(mkHostThrow(rt, err));
        const emsg = err instanceof Error ? err.message : String(err);
        rt.raise(`FFI encode error in '${meta.rilName}': ${emsg}`);
        return $UNIT;
    }
    if (FFI_TRACE) {
        ENV_GLOBAL.console?.error(`[ril:ffi] -> ${meta.rilName}(${jsArgs.map(describeActual).join(", ")})`);
    }
    const pendingBox = pushPendingBox(rt);
    const finishResult = (raw, thrown, isError) => {
        if (pendingBox.pending) {
            const pu = pendingBox.pending;
            pendingBox.pending = null;
            rollbackUndo(undoLog);
            rt.unwindState = pu.state;
            rt.panicMessage = pu.msg;
            rt.exitCode = pu.exitCode;
            return $UNIT;
        }
        if (isError) {
            rollbackUndo(undoLog);
            if (FFI_TRACE) {
                ENV_GLOBAL.console?.error(`[ril:ffi] <- ${meta.rilName} THREW (${Date.now() - t0}ms): ${String(thrown)}`);
            }
            if (meta.returnsFfiError)
                return $err(mkHostThrow(rt, thrown));
            const emsg = thrown instanceof Error ? thrown.message : String(thrown);
            rt.raise(`host '${meta.rilName}' threw: ${emsg}`);
            return $UNIT;
        }
        if (!meta.isAsync &&
            raw !== null &&
            (typeof raw === "object" || typeof raw === "function") &&
            typeof raw["then"] === "function") {
            rollbackUndo(undoLog);
            if (meta.returnsFfiError) {
                return $err(mkTypeMismatch(rt, "$", "synchronous value (not Promise)", "Promise"));
            }
            rt.raise(`host '${meta.rilName}' returned a Promise from a synchronous decl`);
            return $UNIT;
        }
        const mat = $ffiMaterialize(rt, raw, meta.result, "$");
        if (!mat.ok) {
            rollbackUndo(undoLog);
            if (FFI_TRACE) {
                ENV_GLOBAL.console?.error(`[ril:ffi] <- ${meta.rilName} MISMATCH at ${mat.path} (${Date.now() - t0}ms): expected ${mat.expected}, got ${mat.actual}`);
            }
            if (meta.returnsFfiError) {
                return $err(mkTypeMismatch(rt, mat.path, mat.expected, mat.actual));
            }
            rt.raise(`host '${meta.rilName}' return mismatch at ${mat.path}: expected ${mat.expected}, got ${mat.actual}`);
            return $UNIT;
        }
        if (FFI_TRACE) {
            ENV_GLOBAL.console?.error(`[ril:ffi] <- ${meta.rilName} OK (${Date.now() - t0}ms)`);
        }
        return mat.val;
    };
    let raw;
    try {
        raw = hostFn(...jsArgs);
    }
    catch (err) {
        popPendingBox(rt);
        for (let i = revokers.length - 1; i >= 0; i--)
            revokers[i]();
        return finishResult(undefined, err, true);
    }
    popPendingBox(rt);
    if (meta.isAsync) {
        const revokeAll = () => {
            for (let i = revokers.length - 1; i >= 0; i--)
                revokers[i]();
        };
        return {
            $rilAwait: true,
            promise: Promise.resolve(raw),
            onResolve: (resolved) => {
                revokeAll();
                return finishResult(resolved, null, false);
            },
            onReject: (rejected) => {
                revokeAll();
                return finishResult(undefined, rejected, true);
            },
        };
    }
    for (let i = revokers.length - 1; i >= 0; i--)
        revokers[i]();
    return finishResult(raw, null, false);
}
// Inbound guard for TS/JS callers invoking exported `pub fn` Ril functions
export function $wrapRilExport(rt, fn, meta) {
    return (...jsArgs) => {
        const tempBufHandles = [];
        const cleanupBufs = () => {
            for (const hid of tempBufHandles)
                rt.sysBufs?.delete(hid);
        };
        const rilArgs = [];
        for (let i = 0; i < meta.params.length; i++) {
            const p = meta.params[i];
            const mat = $ffiMaterialize(rt, jsArgs[i], p.schema, `arg${i}(${p.name})`, new Set(), tempBufHandles);
            if (!mat.ok) {
                cleanupBufs();
                const err = new TypeError(`RilBoundaryError in '${meta.name}' at ${mat.path}: expected ${mat.expected}, got ${mat.actual}`);
                err.name = "RilBoundaryError";
                throw err;
            }
            rilArgs.push(mat.val);
        }
        const fiber = createFiber();
        if (meta.isAsync) {
            return runAsync(rt, fn, $UNIT, rilArgs, fiber).then((ret) => {
                cleanupBufs();
                if (fiber.unwindState !== UNWIND_NONE) {
                    const msg = fiber.panicMessage ?? "Ril panic";
                    throw new Error(`Ril panic in '${meta.name}': ${msg}`);
                }
                return $ffiEncode(rt, ret, meta.result, "plain", [], null, new Map());
            }, (err) => {
                cleanupBufs();
                throw err;
            });
        }
        let ret;
        try {
            ret = runSync(rt, fn, $UNIT, rilArgs, fiber);
        }
        finally {
            cleanupBufs();
        }
        if (fiber.unwindState !== UNWIND_NONE) {
            const msg = fiber.panicMessage ?? "Ril panic";
            throw new Error(`Ril panic in '${meta.name}': ${msg}`);
        }
        return $ffiEncode(rt, ret, meta.result, "plain", [], null, new Map());
    };
}
registerOps({
    ffiSameHandle(_rt, a, b) {
        const va = $unwrapDraft(a);
        const vb = $unwrapDraft(b);
        return ($isRilObj(va) && $isRilObj(vb) && va.k === K_HANDLE && vb.k === K_HANDLE && va.ref === vb.ref);
    },
});
