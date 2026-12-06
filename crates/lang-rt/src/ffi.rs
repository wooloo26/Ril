//! Native ABI for generated Ril code. Values are managed 64-bit handles.
//! A Runtime pointer belongs to one executing program. Generated code publishes
//! every managed value needed after a safepoint in its current root frame.

use std::io::Write as _;

use num_bigint::BigInt;
use num_traits::{FromPrimitive as _, ToPrimitive as _};

use crate::{
    ObjRef, Object, RtMap, RtStr, Runtime, Value,
    draft::DraftSlot,
    gc::{FieldKind, ObjMut},
    text,
};

macro_rules! runtime_functions {
    ($(fn $name:ident($ctx:ident $(, $arg:ident: $ty:ty)*) $(-> $ret:ty)? $body:block)*) => {
        $(
            #[unsafe(no_mangle)]
            unsafe extern "C" fn $name(raw: *mut Runtime $(, $arg: $ty)*) $(-> $ret)? {
                // SAFETY: the caller owns the live context and calls runtime operations sequentially.
                let $ctx = unsafe { &mut *raw };
                $body
            }
        )*
        const RUNTIME_FNS: &[(&str, *const u8)] = &[
            $((stringify!($name), $name as *const u8)),*
        ];
    };
}

#[unsafe(no_mangle)]
extern "C" fn lrt_create() -> *mut Runtime {
    Box::into_raw(Box::new(Runtime::default()))
}

#[unsafe(no_mangle)]
unsafe extern "C" fn lrt_finish(context: *mut Runtime, value: Value) -> i32 {
    // SAFETY: generated main passes the unique pointer returned by lrt_create exactly once.
    let mut runtime = unsafe { Box::from_raw(context) };
    runtime.finish(value)
}

unsafe fn raw_bytes<'a>(data: *const u8, length: usize) -> &'a [u8] {
    // SAFETY: the module supplies an immutable static data symbol and its actual length.
    unsafe { std::slice::from_raw_parts(data, length) }
}

fn borrow_str(rt: &Runtime, value: Value) -> Option<&str> {
    match rt.gc.object(value) {
        Some(ObjRef::Str(s)) => Some(s.as_str()),
        _ => None,
    }
}

fn read_text(rt: &Runtime, value: Value) -> Result<String, &'static str> {
    borrow_str(rt, value)
        .map(str::to_owned)
        .ok_or("expected str")
}

runtime_functions! {
    fn lrt_cleanup_enter(rt) { rt.enter_cleanup(); }
    fn lrt_cleanup_leave(rt) { rt.leave_cleanup(); }
    fn lrt_write_barrier(rt, parent: Value) { rt.gc.remember_parent(parent); }
    fn lrt_int_literal(rt, data: *const u8, len: usize) -> Value {
        // SAFETY: generated code passes the address and length of the literal's data symbol.
        let data = unsafe { raw_bytes(data, len) };
        if let Ok(text) = std::str::from_utf8(data)
            && let Ok(number) = text.parse::<i64>()
        { return rt.gc.int_i64(number); }
        if let Some(num) = BigInt::parse_bytes(data, 10) { rt.gc.int(num).into() }
        else { rt.raise("invalid native integer literal"); Value::UNIT }
    }
    fn lrt_f64_literal(rt, bits: u64) -> Value { rt.gc.alloc_f64(bits) }
    fn lrt_f64_unbox(rt, value: Value) -> f64 {
        match rt.gc.object(value) {
            Some(ObjRef::F64(bits)) => f64::from_bits(bits),
            _ => {
                rt.raise("expected f64");
                0.0
            }
        }
    }
    fn lrt_to_f64_raw(rt, value: Value) -> f64 {
        if let Some(number) = rt.gc.integer(value) {
            number.to_f64().unwrap_or_else(|| {
                if number.is_negative() {
                    f64::NEG_INFINITY
                } else {
                    f64::INFINITY
                }
            })
        } else {
            rt.raise("expected int");
            0.0
        }
    }
    fn lrt_f64_rem_raw(_rt, a: f64, b: f64) -> f64 { a % b }
    fn lrt_string(rt, data: *const u8, len: usize) -> Value {
        // SAFETY: generated code passes a rodata symbol alive for the entire Runtime execution.
        let data: &'static [u8] = unsafe { std::slice::from_raw_parts(data, len) };
        match std::str::from_utf8(data) {
            Ok(text) => rt.gc.intern_static_str(text),
            Err(_) => { rt.raise("invalid native string literal"); Value::UNIT }
        }
    }
    fn lrt_bytes(rt, data: *const u8, len: usize) -> Value {
        // SAFETY: generated code passes the address and length of the bytes' data symbol.
        let data = unsafe { raw_bytes(data, len) };
        rt.gc.alloc(Object::Bytes(std::borrow::Cow::Owned(data.to_vec())))
    }
    fn lrt_static_string(rt, data: *const u8, len: usize) -> Value {
        // SAFETY: generated code passes a rodata symbol alive for the entire Runtime execution.
        let data: &'static [u8] = unsafe { std::slice::from_raw_parts(data, len) };
        match std::str::from_utf8(data) {
            Ok(text) => rt.gc.intern_static_str(text),
            Err(_) => { rt.raise("invalid static string resource"); Value::UNIT }
        }
    }
    fn lrt_static_bytes(rt, data: *const u8, len: usize) -> Value {
        // SAFETY: generated code passes a rodata symbol alive for the entire Runtime execution.
        let data: &'static [u8] = unsafe { std::slice::from_raw_parts(data, len) };
        rt.gc.alloc(Object::Bytes(std::borrow::Cow::Borrowed(data)))
    }
    fn lrt_int_add(rt, a: Value, b: Value) -> Value { numeric(rt, "+", a, b) }
    fn lrt_int_sub(rt, a: Value, b: Value) -> Value { numeric(rt, "-", a, b) }
    fn lrt_int_mul(rt, a: Value, b: Value) -> Value { numeric(rt, "*", a, b) }
    fn lrt_int_div(rt, a: Value, b: Value) -> Value { numeric(rt, "/", a, b) }
    fn lrt_int_rem(rt, a: Value, b: Value) -> Value { numeric(rt, "%", a, b) }
    fn lrt_int_and(rt, a: Value, b: Value) -> Value { numeric(rt, "&", a, b) }
    fn lrt_int_or(rt, a: Value, b: Value) -> Value { numeric(rt, "|", a, b) }
    fn lrt_int_xor(rt, a: Value, b: Value) -> Value { numeric(rt, "^", a, b) }
    fn lrt_int_shl(rt, a: Value, b: Value) -> Value { numeric(rt, "<<", a, b) }
    fn lrt_int_shr(rt, a: Value, b: Value) -> Value { numeric(rt, ">>", a, b) }
    fn lrt_equal(rt, a: Value, b: Value) -> Value { numeric(rt, "==", a, b) }
    fn lrt_not_equal(rt, a: Value, b: Value) -> Value { numeric(rt, "!=", a, b) }
    fn lrt_lt(rt, a: Value, b: Value) -> Value { numeric(rt, "<", a, b) }
    fn lrt_le(rt, a: Value, b: Value) -> Value { numeric(rt, "<=", a, b) }
    fn lrt_gt(rt, a: Value, b: Value) -> Value { numeric(rt, ">", a, b) }
    fn lrt_ge(rt, a: Value, b: Value) -> Value { numeric(rt, ">=", a, b) }
    fn lrt_neg(rt, a: Value) -> Value { unary(rt, "-", a) }
    fn lrt_not(rt, a: Value) -> Value { unary(rt, "!", a) }
    fn lrt_bit_not(rt, a: Value) -> Value { unary(rt, "~", a) }
    fn lrt_time_now_ms(rt) -> Value {
        let ms = rt.now_ms();
        rt.gc.int_i64(ms)
    }
    fn lrt_time_now_ns(rt) -> Value { crate::sys::time_now_ns(rt) }
    fn lrt_time_sleep_ms(rt, ms: Value) -> Value {
        if let Some(millis) = rt.gc.integer(ms).and_then(|n| n.to_u64())
            && millis > 0
        {
            std::thread::sleep(std::time::Duration::from_millis(millis));
        }
        Value::UNIT
    }
    fn lrt_eprint(rt, value: Value) -> Value { crate::sys::eprint(rt, value) }
    fn lrt_read_stdin_bytes(rt) -> Value { crate::sys::read_stdin_bytes(rt) }
    fn lrt_env_args(rt) -> Value { crate::sys::env_args(rt) }
    fn lrt_env_var(rt, name: Value) -> Value { crate::sys::env_var(rt, name) }
    fn lrt_env_vars(rt) -> Value { crate::sys::env_vars(rt) }
    fn lrt_env_current_dir(rt) -> Value { crate::sys::env_current_dir(rt) }
    fn lrt_fs_read_bytes(rt, path: Value) -> Value { crate::sys::fs_read_bytes(rt, path) }
    fn lrt_fs_write_bytes(rt, path: Value, data: Value) -> Value { crate::sys::fs_write_bytes(rt, path, data) }
    fn lrt_fs_read_dir(rt, path: Value) -> Value { crate::sys::fs_read_dir(rt, path) }
    fn lrt_fs_metadata(rt, path: Value) -> Value { crate::sys::fs_metadata(rt, path) }
    fn lrt_fs_canonicalize(rt, path: Value) -> Value { crate::sys::fs_canonicalize(rt, path) }
    fn lrt_fs_create_dir_all(rt, path: Value) -> Value { crate::sys::fs_create_dir_all(rt, path) }
    fn lrt_fs_remove_file(rt, path: Value) -> Value { crate::sys::fs_remove_file(rt, path) }
    fn lrt_fs_remove_dir_all(rt, path: Value) -> Value { crate::sys::fs_remove_dir_all(rt, path) }
    fn lrt_fs_rename(rt, from: Value, to: Value) -> Value { crate::sys::fs_rename(rt, from, to) }
    fn lrt_fs_make_temp_dir(rt, prefix: Value) -> Value { crate::sys::fs_make_temp_dir(rt, prefix) }
    fn lrt_proc_run(rt, program: Value, args: Value, cwd: Value, env: Value, clear_env: Value, stdin: Value, timeout_ms: Value) -> Value {
        crate::sys::proc_run(rt, program, args, cwd, env, clear_env, stdin, timeout_ms)
    }
    fn lrt_proc_exit(rt, code: Value) -> Value { crate::sys::proc_exit(rt, code) }
    fn lrt_proc_spawn(rt, program: Value, args: Value, cwd: Value, env: Value, clear_env: Value, stdin: Value) -> Value {
        crate::sys::proc_spawn(rt, program, args, cwd, env, clear_env, stdin)
    }
    fn lrt_proc_wait(rt, handle: Value, timeout_ms: Value) -> Value { crate::sys::proc_wait(rt, handle, timeout_ms) }
    fn lrt_proc_try_wait(rt, handle: Value) -> Value { crate::sys::proc_try_wait(rt, handle) }
    fn lrt_proc_kill(rt, handle: Value) -> Value { crate::sys::proc_kill(rt, handle) }
    fn lrt_to_f64(rt, value: Value) -> Value {
        if let Some(number) = rt.gc.integer(value) {
            let f = number.to_f64().unwrap_or_else(|| {
                if number.is_negative() {
                    f64::NEG_INFINITY
                } else {
                    f64::INFINITY
                }
            });
            rt.gc.alloc_f64(f.to_bits())
        } else {
            rt.raise("expected int");
            Value::UNIT
        }
    }
    fn lrt_trunc(rt, value: Value) -> Value { float_to_int(rt, value) }
    fn lrt_parse_f64(rt, value: Value) -> Value {
        let parsed = match rt.gc.object(value) {
            Some(ObjRef::Str(text)) => {
                let s = text.as_str();
                (!s.is_empty() && !s.as_bytes().iter().any(u8::is_ascii_whitespace))
                    .then(|| s.parse::<f64>().ok().filter(|v| v.is_finite()))
                    .flatten()
            }
            _ => return rt.checked(Err("Numeric::parse_f64 requires str")),
        };
        let item = parsed.map(|v| rt.gc.alloc_f64(v.to_bits()));
        text::option(&mut rt.gc, item)
    }
    fn lrt_math_floor(rt, value: Value) -> Value { math_unary(rt, value, f64::floor) }
    fn lrt_math_ceil(rt, value: Value) -> Value { math_unary(rt, value, f64::ceil) }
    fn lrt_math_round(rt, value: Value) -> Value { math_unary(rt, value, f64::round) }
    fn lrt_math_trunc(rt, value: Value) -> Value { math_unary(rt, value, f64::trunc) }
    fn lrt_math_sqrt(rt, value: Value) -> Value { math_unary(rt, value, f64::sqrt) }
    fn lrt_math_pow(rt, a: Value, b: Value) -> Value { math_binary(rt, a, b, f64::powf) }
    fn lrt_math_exp(rt, value: Value) -> Value { math_unary(rt, value, f64::exp) }
    fn lrt_math_ln(rt, value: Value) -> Value { math_unary(rt, value, f64::ln) }
    fn lrt_math_sin(rt, value: Value) -> Value { math_unary(rt, value, f64::sin) }
    fn lrt_math_cos(rt, value: Value) -> Value { math_unary(rt, value, f64::cos) }
    fn lrt_math_tan(rt, value: Value) -> Value { math_unary(rt, value, f64::tan) }
    fn lrt_math_atan2(rt, y: Value, x: Value) -> Value { math_binary(rt, y, x, f64::atan2) }
    fn lrt_print(rt, value: Value) -> Value { print(rt, value) }
    fn lrt_panic(rt, message: Value) -> Value {
        let text = read_text(rt, message).unwrap_or_else(|message| message.into());
        rt.raise(text);
        Value::UNIT
    }
    fn lrt_panic_take(rt) -> Value {
        let message = rt.take_panic().unwrap_or_default();
        rt.gc.alloc(Object::Str(RtStr::new(message)))
    }
    fn lrt_len(rt, value: Value) -> Value {
        let value = if rt.gc.has_drafts == 0 {
            value
        } else {
            rt.gc.draft_read(value).unwrap_or(value)
        };
        let len = match rt.gc.object(value) {
            Some(ObjRef::Str(s)) => s.scalar_len(),
            Some(ObjRef::Bytes(bytes)) => bytes.len(),
            Some(ObjRef::Array(items) | ObjRef::Tuple(items)) => items.len(),
            Some(ObjRef::FloatArray(items)) => items.len(),
            Some(ObjRef::Map(map)) => map.len(),
            _ => { rt.raise("len requires a collection, bytes, or str"); return Value::UNIT; }
        };
        match i64::try_from(len) {
            Ok(len) => rt.gc.int_i64(len),
            Err(_) => rt.gc.int(len.into()).into(),
        }
    }
    fn lrt_inspect(rt, value: Value) -> Value {
        let text = rt.gc.inspect(value);
        rt.gc.alloc(Object::Str(RtStr::new(text)))
    }
    fn lrt_inspect_typed(rt, value: Value, plan: Value) -> Value {
        let text = rt.gc.inspect_typed(value, plan);
        rt.gc.alloc(Object::Str(RtStr::new(text)))
    }
    fn lrt_text(rt, value: Value) -> Value {
        if matches!(rt.gc.object(value), Some(ObjRef::Str(_))) { value }
        else { let text = rt.gc.inspect(value); rt.gc.alloc(Object::Str(RtStr::new(text))) }
    }
    fn lrt_concat(rt, left: Value, right: Value) -> Value {
        let combined = match (borrow_str(rt, left), borrow_str(rt, right)) {
            (Some(l), Some(r)) => {
                let mut out = String::with_capacity(l.len() + r.len());
                out.push_str(l);
                out.push_str(r);
                Ok(out)
            }
            _ => Err("expected str"),
        };
        match combined {
            Ok(text) => rt.gc.alloc(Object::Str(RtStr::new(text))),
            Err(msg) => { rt.raise(msg); Value::UNIT }
        }
    }
    fn lrt_concat_many(rt, parts: Value) -> Value {
        let Some(ObjRef::Array(items)) = rt.gc.object(parts) else {
            rt.raise("lrt_concat_many requires an array");
            return Value::UNIT;
        };
        let mut total_len = 0usize;
        for &item in items {
            match rt.gc.object(item) {
                Some(ObjRef::Str(s)) => total_len = total_len.saturating_add(s.len()),
                _ => {
                    rt.raise("expected str");
                    return Value::UNIT;
                }
            }
        }
        let mut out = String::with_capacity(total_len);
        for &item in items {
            if let Some(ObjRef::Str(s)) = rt.gc.object(item) {
                out.push_str(s);
            }
        }
        rt.gc.alloc(Object::Str(RtStr::new(out)))
    }
    fn lrt_str_starts_with(rt, value: Value, prefix: Value) -> Value {
        let test = match (borrow_str(rt, value), borrow_str(rt, prefix)) {
            (Some(text), Some(prefix)) => Ok(Value::boolean(text.starts_with(prefix))),
            _ => Err("expected str"),
        };
        rt.checked(test)
    }
    fn lrt_str_ends_with(rt, value: Value, suffix: Value) -> Value {
        let test = match (borrow_str(rt, value), borrow_str(rt, suffix)) {
            (Some(text), Some(suffix)) => Ok(Value::boolean(text.ends_with(suffix))),
            _ => Err("expected str"),
        };
        rt.checked(test)
    }
    fn lrt_str_at(rt, value: Value, index: Value) -> Value {
        let Some(item) = text::str_at(&rt.gc, value, index) else {
            rt.raise("index out of bounds");
            return Value::UNIT;
        };
        rt.gc.int_i64(i64::from(item))
    }
    fn lrt_str_scalars(rt, value: Value) -> Value {
        let codes: Vec<i64> = match rt.gc.object(value) {
            Some(ObjRef::Str(text)) => text
                .as_str()
                .chars()
                .map(|scalar| i64::from(u32::from(scalar)))
                .collect(),
            _ => return rt.checked(Err("String::scalars requires str")),
        };
        let items: Vec<Value> = codes.into_iter().map(|code| rt.gc.int_i64(code)).collect();
        rt.gc.alloc_array(items)
    }
    fn lrt_str_from_scalars(rt, values: Value) -> Value {
        let result = text::scalars(&rt.gc, values).map(|text| rt.gc.alloc(Object::Str(RtStr::new(text))));
        text::option(&mut rt.gc, result)
    }
    fn lrt_bytes_from_array(rt, values: Value) -> Value {
        let result = text::bytes(&rt.gc, values)
            .map(|bytes| rt.gc.alloc(Object::Bytes(std::borrow::Cow::Owned(bytes))));
        text::option(&mut rt.gc, result)
    }
    fn lrt_encode_utf8(rt, value: Value) -> Value {
        match rt.gc.object(value) {
            Some(ObjRef::Str(text)) => {
                rt.gc
                    .alloc(Object::Bytes(std::borrow::Cow::Owned(text.as_bytes().to_vec())))
            }
            _ => rt.checked(Err("String::encode_utf8 requires str")),
        }
    }
    fn lrt_decode_utf8(rt, value: Value) -> Value {
        let result = match rt.gc.object(value) {
            Some(ObjRef::Bytes(bytes)) => std::str::from_utf8(bytes).ok().map(str::to_owned),
            _ => return rt.checked(Err("String::decode_utf8 requires bytes")),
        };
        let item = result.map(|text| rt.gc.alloc(Object::Str(RtStr::new(text))));
        text::option(&mut rt.gc, item)
    }
    fn lrt_register_shape(rt, id: u64, data: *const u8, len: usize) {
        // SAFETY: generated startup passes a rodata symbol alive for the program lifetime.
        let data = unsafe { raw_bytes(data, len) };
        if let Ok(shape_id) = u32::try_from(id) {
            let mut names = Vec::new();
            let mut kinds = Vec::new();
            if !data.is_empty() {
                for part in data.split(|&b| b == 0) {
                    if let Some((&tag, rest)) = part.split_first() {
                        kinds.push(if tag == b'F' {
                            FieldKind::RawF64
                        } else {
                            FieldKind::GcValue
                        });
                        names.push(std::str::from_utf8(rest).unwrap_or("").to_owned());
                    }
                }
            }
            rt.gc.register_record_shape(shape_id, names, kinds);
        }
    }
    fn lrt_array(rt) -> Value { rt.gc.alloc_array(Vec::new()) }
    fn lrt_array_get(rt, target: Value, key: Value) -> Value {
        let has_drafts = rt.gc.has_drafts != 0;
        let target = if has_drafts {
            rt.gc.draft_read(target).unwrap_or(target)
        } else {
            target
        };
        let index = key
            .small_int()
            .and_then(|n| usize::try_from(n).ok())
            .or_else(|| rt.gc.integer(key).and_then(|k| k.to_usize()));
        let Some(idx) = index else {
            rt.raise("index out of bounds");
            return Value::UNIT;
        };
        let value = match rt.gc.object(target) {
            Some(ObjRef::Array(values)) => match values.get(idx) {
                Some(&v) => v,
                None => {
                    rt.raise("index out of bounds");
                    return Value::UNIT;
                }
            },
            _ => {
                rt.raise("expected array");
                return Value::UNIT;
            }
        };
        if !has_drafts {
            return value;
        }
        let child = rt.gc.draft_child(target, DraftSlot::Element(idx), value);
        rt.checked(child.ok_or("index out of bounds"))
    }
    fn lrt_array_set(rt, target: Value, key: Value, value: Value) -> Value {
        let has_drafts = rt.gc.has_drafts != 0;
        let target = if has_drafts {
            rt.gc.draft_read(target).unwrap_or(target)
        } else {
            target
        };
        let value = if has_drafts {
            match rt.gc.draft_insertion(target, value) {
                Ok(v) => v,
                Err(message) => return rt.checked(Err(message)),
            }
        } else {
            value
        };
        let index = key
            .small_int()
            .and_then(|n| usize::try_from(n).ok())
            .or_else(|| rt.gc.integer(key).and_then(|k| k.to_usize()));
        let Some(idx) = index else {
            rt.raise("index out of bounds");
            return Value::UNIT;
        };
        match rt.gc.object_mut(target) {
            Some(ObjMut::Array(values)) => {
                if let Some(slot) = values.as_mut_slice().get_mut(idx) {
                    *slot = value;
                    rt.gc.write_barrier(target, value);
                } else {
                    rt.raise("index out of bounds");
                }
            }
            _ => rt.raise("expected array"),
        }
        Value::UNIT
    }
    fn lrt_f64_array(rt) -> Value { rt.gc.alloc_float_array(Vec::new()) }
    fn lrt_f64_array_push(rt, target: Value, val: f64) -> Value {
        let target = if rt.gc.has_drafts == 0 {
            target
        } else {
            rt.gc.draft_read(target).unwrap_or(target)
        };
        match rt.gc.object_mut(target) {
            Some(ObjMut::FloatArray(values)) => values.push(val),
            Some(ObjMut::Array(_)) => {
                let boxed = rt.gc.alloc_f64(val.to_bits());
                if let Some(ObjMut::Array(values)) = rt.gc.object_mut(target) {
                    values.push(boxed);
                    rt.gc.write_barrier(target, boxed);
                }
            }
            _ => rt.raise("f64 array push requires an array"),
        }
        Value::UNIT
    }
    fn lrt_f64_array_get(rt, target: Value, key: Value) -> f64 {
        let target = if rt.gc.has_drafts == 0 {
            target
        } else {
            rt.gc.draft_read(target).unwrap_or(target)
        };
        let index = key
            .small_int()
            .and_then(|n| usize::try_from(n).ok())
            .or_else(|| rt.gc.integer(key).and_then(|k| k.to_usize()));
        let Some(idx) = index else {
            rt.raise("index out of bounds");
            return 0.0;
        };
        match rt.gc.object(target) {
            Some(ObjRef::FloatArray(values)) => {
                if let Some(&val) = values.get(idx) {
                    return val;
                }
                rt.raise("index out of bounds");
                0.0
            }
            Some(ObjRef::Array(values)) => {
                if let Some(&val) = values.get(idx)
                    && let Some(ObjRef::F64(bits)) = rt.gc.object(val)
                {
                    return f64::from_bits(bits);
                }
                rt.raise("index out of bounds");
                0.0
            }
            _ => {
                rt.raise("expected array");
                0.0
            }
        }
    }
    fn lrt_f64_array_set(rt, target: Value, key: Value, val: f64) -> Value {
        let target = if rt.gc.has_drafts == 0 {
            target
        } else {
            rt.gc.draft_read(target).unwrap_or(target)
        };
        let index = key
            .small_int()
            .and_then(|n| usize::try_from(n).ok())
            .or_else(|| rt.gc.integer(key).and_then(|k| k.to_usize()));
        let Some(idx) = index else {
            rt.raise("index out of bounds");
            return Value::UNIT;
        };
        match rt.gc.object_mut(target) {
            Some(ObjMut::FloatArray(values)) => {
                if let Some(slot) = values.as_mut_slice().get_mut(idx) {
                    *slot = val;
                } else {
                    rt.raise("index out of bounds");
                }
            }
            Some(ObjMut::Array(_)) => {
                let boxed = rt.gc.alloc_f64(val.to_bits());
                if let Some(ObjMut::Array(values)) = rt.gc.object_mut(target) {
                    if let Some(slot) = values.as_mut_slice().get_mut(idx) {
                        *slot = boxed;
                        rt.gc.write_barrier(target, boxed);
                    } else {
                        rt.raise("index out of bounds");
                    }
                }
            }
            _ => rt.raise("expected array"),
        }
        Value::UNIT
    }
    fn lrt_record_get_f64(rt, target: Value, idx: u64) -> f64 {
        let idx = usize::try_from(idx).unwrap_or(usize::MAX);
        let target = if rt.gc.has_drafts == 0 {
            target
        } else {
            rt.gc.draft_read(target).unwrap_or(target)
        };
        let Some(ObjRef::Record { shape, fields }) = rt.gc.object(target) else {
            rt.raise("expected record");
            return 0.0;
        };
        let Some(&value) = fields.get(idx) else {
            rt.raise("record field index out of bounds");
            return 0.0;
        };
        if rt.gc.record_field_kind(shape, idx) == FieldKind::RawF64 {
            f64::from_bits(value.0)
        } else if let Some(ObjRef::F64(bits)) = rt.gc.object(value) {
            f64::from_bits(bits)
        } else {
            rt.raise("expected f64 record field");
            0.0
        }
    }
    fn lrt_record_set_f64(rt, target: Value, idx: u64, val: f64) -> Value {
        let idx = usize::try_from(idx).unwrap_or(usize::MAX);
        let target = if rt.gc.has_drafts == 0 {
            target
        } else {
            rt.gc.draft_read(target).unwrap_or(target)
        };
        let Some(ObjRef::Record { shape, .. }) = rt.gc.object(target) else {
            rt.raise("expected record");
            return Value::UNIT;
        };
        let is_raw = rt.gc.record_field_kind(shape, idx) == FieldKind::RawF64;
        let stored = if is_raw {
            Value(val.to_bits())
        } else {
            rt.gc.alloc_f64(val.to_bits())
        };
        if let Some(ObjMut::Record { fields }) = rt.gc.object_mut(target) {
            if let Some(slot) = fields.get_mut(idx) {
                *slot = stored;
                if !is_raw {
                    rt.gc.write_barrier(target, stored);
                }
            } else {
                rt.raise("record field index out of bounds");
            }
        }
        Value::UNIT
    }
    fn lrt_tuple(rt) -> Value { rt.gc.alloc(Object::Tuple(Vec::new())) }
    fn lrt_record0(rt, shape: u64) -> Value {
        let shape = u32::try_from(shape).unwrap_or(0);
        rt.gc.alloc_record(shape, &[])
    }
    fn lrt_record1(rt, shape: u64, f0: Value) -> Value {
        let shape = u32::try_from(shape).unwrap_or(0);
        rt.gc.alloc_record(shape, &[f0])
    }
    fn lrt_record2(rt, shape: u64, f0: Value, f1: Value) -> Value {
        let shape = u32::try_from(shape).unwrap_or(0);
        rt.gc.alloc_record(shape, &[f0, f1])
    }
    fn lrt_record3(rt, shape: u64, f0: Value, f1: Value, f2: Value) -> Value {
        let shape = u32::try_from(shape).unwrap_or(0);
        rt.gc.alloc_record(shape, &[f0, f1, f2])
    }
    fn lrt_record4(rt, shape: u64, f0: Value, f1: Value, f2: Value, f3: Value) -> Value {
        let shape = u32::try_from(shape).unwrap_or(0);
        rt.gc.alloc_record(shape, &[f0, f1, f2, f3])
    }
    fn lrt_record_new(rt, shape: u64, len: u64) -> Value {
        let shape = u32::try_from(shape).unwrap_or(0);
        let len = usize::try_from(len).unwrap_or(0);
        rt.gc.alloc_record_zeroed(shape, len)
    }
    fn lrt_record_get(rt, target: Value, idx: u64) -> Value {
        let idx = usize::try_from(idx).unwrap_or(usize::MAX);
        let has_drafts = rt.gc.has_drafts != 0;
        let target = if has_drafts {
            rt.gc.draft_read(target).unwrap_or(target)
        } else {
            target
        };
        let Some(ObjRef::Record { shape, fields }) = rt.gc.object(target) else {
            rt.raise("expected record");
            return Value::UNIT;
        };
        let Some(&value) = fields.get(idx) else {
            rt.raise("record field index out of bounds");
            return Value::UNIT;
        };
        if rt.gc.record_field_kind(shape, idx) == FieldKind::RawF64 {
            return rt.gc.alloc_f64(value.0);
        }
        if !has_drafts {
            return value;
        }
        let child = rt.gc.draft_child(target, DraftSlot::RecordSlot(idx), value);
        rt.checked(child.ok_or("record field missing"))
    }
    fn lrt_record_set(rt, target: Value, idx: u64, value: Value) -> Value {
        let idx = usize::try_from(idx).unwrap_or(usize::MAX);
        let has_drafts = rt.gc.has_drafts != 0;
        let target = if has_drafts {
            rt.gc.draft_read(target).unwrap_or(target)
        } else {
            target
        };
        let value = if has_drafts {
            match rt.gc.draft_insertion(target, value) {
                Ok(v) => v,
                Err(message) => return rt.checked(Err(message)),
            }
        } else {
            value
        };
        let Some(ObjRef::Record { shape, .. }) = rt.gc.object(target) else {
            rt.raise("expected record");
            return Value::UNIT;
        };
        let is_raw = rt.gc.record_field_kind(shape, idx) == FieldKind::RawF64;
        let stored = if is_raw {
            let Some(ObjRef::F64(bits)) = rt.gc.object(value) else {
                rt.raise("expected f64");
                return Value::UNIT;
            };
            Value(bits)
        } else {
            value
        };
        match rt.gc.object_mut(target) {
            Some(ObjMut::Record { fields }) => {
                if let Some(slot) = fields.get_mut(idx) {
                    *slot = stored;
                    if !is_raw {
                        rt.gc.write_barrier(target, stored);
                    }
                } else {
                    rt.raise("record field index out of bounds");
                }
            }
            _ => rt.raise("expected record"),
        }
        Value::UNIT
    }
    fn lrt_map(rt) -> Value { rt.gc.alloc(Object::Map(RtMap::new())) }
    fn lrt_array_pop(rt, target: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        let item = match rt.gc.object_mut(target) {
            Some(ObjMut::Array(values)) => values.pop(),
            Some(ObjMut::FloatArray(values)) => {
                let popped = values.pop();
                popped.map(|f| rt.gc.alloc_f64(f.to_bits()))
            }
            _ => return rt.checked(Err("Array::pop requires an array")),
        };
        text::option(&mut rt.gc, item)
    }
    fn lrt_array_swap(rt, target: Value, i: Value, j: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        let (Some(i), Some(j)) = (
            rt.gc.integer(i).and_then(|n| n.to_usize()),
            rt.gc.integer(j).and_then(|n| n.to_usize()),
        ) else {
            rt.raise("index out of bounds");
            return Value::UNIT;
        };
        match rt.gc.object_mut(target) {
            Some(ObjMut::Array(values)) if i < values.len() && j < values.len() => {
                values.swap(i, j);
            }
            Some(ObjMut::FloatArray(values)) if i < values.len() && j < values.len() => {
                values.swap(i, j);
            }
            Some(ObjMut::Array(_) | ObjMut::FloatArray(_)) => rt.raise("index out of bounds"),
            _ => rt.raise("Array::swap requires an array"),
        }
        Value::UNIT
    }
    fn lrt_array_remove(rt, target: Value, index: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        let Some(index) = rt.gc.integer(index).and_then(|n| n.to_usize()) else {
            rt.raise("index out of bounds");
            return Value::UNIT;
        };
        match rt.gc.object_mut(target) {
            Some(ObjMut::Array(values)) if index < values.len() => values.remove(index),
            Some(ObjMut::FloatArray(values)) if index < values.len() => {
                let f = values.remove(index);
                rt.gc.alloc_f64(f.to_bits())
            }
            Some(ObjMut::Array(_) | ObjMut::FloatArray(_)) => {
                rt.raise("index out of bounds");
                Value::UNIT
            }
            _ => rt.checked(Err("Array::remove requires an array")),
        }
    }
    fn lrt_map_replace(rt, target: Value, key: Value, value: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        let hash = rt.gc.bisim_hash(key);
        let existing = match rt.gc.object(target) {
            Some(ObjRef::Map(map)) => {
                map.find_index(hash, |stored| rt.gc.equal(stored, key).unwrap_or(false))
            }
            _ => return rt.checked(Err("Map::replace requires a map")),
        };
        let previous = match existing {
            Some(index) => {
                let prev = if let Some(ObjMut::Map(map)) = rt.gc.object_mut(target) {
                    map.value_mut(index).map(|slot| std::mem::replace(slot, value))
                } else {
                    None
                };
                rt.gc.write_barrier(target, value);
                prev
            }
            None => {
                let inserted = match rt.gc.draft_insertion(target, value) {
                    Ok(v) => v,
                    Err(message) => return rt.checked(Err(message)),
                };
                if let Some(ObjMut::Map(map)) = rt.gc.object_mut(target) {
                    map.push_new(hash, key, inserted);
                }
                rt.gc.write_barrier(target, key);
                rt.gc.write_barrier(target, inserted);
                None
            }
        };
        text::option(&mut rt.gc, previous)
    }
    fn lrt_map_remove(rt, target: Value, key: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        let hash = rt.gc.bisim_hash(key);
        let existing = match rt.gc.object(target) {
            Some(ObjRef::Map(map)) => {
                map.find_index(hash, |stored| rt.gc.equal(stored, key).unwrap_or(false))
            }
            _ => return rt.checked(Err("Map::remove requires a map")),
        };
        let removed = existing.and_then(|index| {
            if let Some(ObjMut::Map(map)) = rt.gc.object_mut(target) {
                map.remove_at(index).map(|(_, v)| v)
            } else {
                None
            }
        });
        text::option(&mut rt.gc, removed)
    }
    fn lrt_map_pop_entry(rt, target: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        let removed = match rt.gc.object_mut(target) {
            Some(ObjMut::Map(map)) if !map.is_empty() => map.remove_at(map.len() - 1),
            Some(ObjMut::Map(_)) => None,
            _ => return rt.checked(Err("Map::pop_entry requires a map")),
        };
        let item = removed.map(|(k, v)| rt.gc.alloc(Object::Tuple(vec![k, v])));
        text::option(&mut rt.gc, item)
    }
    fn lrt_map_contains(rt, target: Value, key: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        let hash = rt.gc.bisim_hash(key);
        match rt.gc.object(target) {
            Some(ObjRef::Map(map)) => Value::boolean(
                map.find_index(hash, |stored| rt.gc.equal(stored, key).unwrap_or(false))
                    .is_some(),
            ),
            _ => rt.checked(Err("in(...) requires a map or set")),
        }
    }
    fn lrt_map_keys(rt, target: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        let keys: Vec<Value> = match rt.gc.object(target) {
            Some(ObjRef::Map(map)) => map.entries().iter().map(|&(_, k, _)| k).collect(),
            _ => return rt.checked(Err("Map::keys requires a map")),
        };
        rt.gc.alloc_array(keys)
    }
    fn lrt_map_entries(rt, target: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        let pairs: Vec<(Value, Value)> = match rt.gc.object(target) {
            Some(ObjRef::Map(map)) => map.entries().iter().map(|&(_, k, v)| (k, v)).collect(),
            _ => return rt.checked(Err("Map::entries requires a map")),
        };
        let out = rt.gc.alloc_array(Vec::with_capacity(pairs.len()));
        rt.gc.pin(out);
        rt.gc.pin(target);
        for (k, v) in pairs {
            let pair = rt.gc.alloc(Object::Tuple(vec![k, v]));
            if let Some(ObjMut::Array(items)) = rt.gc.object_mut(out) {
                items.push(pair);
            }
        }
        rt.gc.unpin(target);
        rt.gc.unpin(out);
        out
    }
    fn lrt_register_tag(rt, id: u64, data: *const u8, len: usize) {
        // SAFETY: generated startup passes a rodata symbol alive for the program lifetime.
        let data = unsafe { raw_bytes(data, len) };
        if let Ok(name) = std::str::from_utf8(data)
            && let Ok(tag_id) = u32::try_from(id)
        {
            rt.gc.register_tag_name(tag_id, name);
        }
    }
    fn lrt_tag1(rt, tag_id: u64, v0: Value) -> Value {
        let tag = u32::try_from(tag_id).unwrap_or(0);
        rt.gc.alloc_tag1(tag, v0)
    }
    fn lrt_tag2(rt, tag_id: u64, v0: Value, v1: Value) -> Value {
        let tag = u32::try_from(tag_id).unwrap_or(0);
        rt.gc.alloc_tag2(tag, v0, v1)
    }
    fn lrt_tag_n(rt, tag_id: u64) -> Value {
        let tag = u32::try_from(tag_id).unwrap_or(0);
        rt.gc.alloc(Object::TagN { tag, values: Vec::new() })
    }
    fn lrt_is_tag_id(rt, object: Value, expected: u64) -> Value {
        let Ok(expected) = u32::try_from(expected) else {
            return Value::FALSE;
        };
        let object = if rt.gc.has_drafts == 0 {
            object
        } else {
            rt.gc.draft_read(object).unwrap_or(object)
        };
        if let Some(unit_id) = object.unit_tag_id() {
            return Value::boolean(unit_id == expected);
        }
        Value::boolean(matches!(
            rt.gc.object(object),
            Some(
                ObjRef::Tag1 { tag, .. }
                    | ObjRef::Tag2 { tag, .. }
                    | ObjRef::TagN { tag, .. }
            ) if tag == expected
        ))
    }
    fn lrt_append(rt, target: Value, value: Value) -> Value {
        let has_drafts = rt.gc.has_drafts != 0;
        let target = if has_drafts {
            rt.gc.draft_read(target).unwrap_or(target)
        } else {
            target
        };
        let value = if has_drafts {
            match rt.gc.draft_insertion(target, value) {
                Ok(value) => value,
                Err(message) => return rt.checked(Err(message)),
            }
        } else {
            value
        };
        if matches!(rt.gc.object(target), Some(ObjRef::FloatArray(_))) {
            let Some(ObjRef::F64(bits)) = rt.gc.object(value) else {
                rt.raise("expected f64");
                return Value::UNIT;
            };
            let f = f64::from_bits(bits);
            if let Some(ObjMut::FloatArray(values)) = rt.gc.object_mut(target) {
                values.push(f);
            }
            return Value::UNIT;
        }
        match rt.gc.object_mut(target) {
            Some(ObjMut::Array(values)) => {
                values.push(value);
                rt.gc.write_barrier(target, value);
            }
            Some(ObjMut::Tuple(values) | ObjMut::TagN { values }) => {
                values.push(value);
                rt.gc.write_barrier(target, value);
            }
            _ => rt.raise("append destination is not a sequence"),
        }
        Value::UNIT
    }
    fn lrt_store(rt, target: Value, key: Value, value: Value) -> Value {
        store(rt, target, key, value)
    }
    fn lrt_load(rt, target: Value, key: Value) -> Value {
        let value = load(rt, target, key);
        rt.checked(value.ok_or("index or member is missing"))
    }
    fn lrt_iter_at(rt, target: Value, position: Value) -> Value {
        let value = iter_at(rt, target, position);
        rt.checked(value.ok_or("iteration position is outside the collection"))
    }
    fn lrt_safe_load(rt, target: Value, key: Value) -> Value {
        let value = load(rt, target, key);
        text::option(&mut rt.gc, value)
    }
    fn lrt_slice(rt, target: Value, start: Value, end: Value, inclusive: Value) -> Value {
        let result = slice(rt, target, start, end, inclusive == Value::TRUE).ok_or("slice bounds are outside the collection");
        rt.checked(result)
    }
    fn lrt_safe_slice(rt, target: Value, start: Value, end: Value, inclusive: Value) -> Value {
        let result = slice(rt, target, start, end, inclusive == Value::TRUE);
        text::option(&mut rt.gc, result)
    }
    fn lrt_safe_member(rt, target: Value, key: Value) -> Value {
        let target = if rt.gc.draft_nodes.is_empty() {
            target
        } else {
            rt.gc.draft_read(target).unwrap_or(target)
        };
        if target == Value::NONE {
            return target;
        }
        let payload = match rt.gc.object(target) {
            Some(ObjRef::Tag1 {
                tag: crate::gc::TAG_SOME,
                payload,
            }) => Some(payload),
            _ => {
                rt.raise("safe member requires an Option");
                return Value::UNIT;
            }
        };
        if let Some(raw) = payload
            && let Some(payload) = rt.gc.draft_child(target, DraftSlot::Element(0), raw)
            && let Some(value) = load(rt, payload, key)
        {
            rt.gc.alloc_tag1(crate::gc::TAG_SOME, value)
        } else {
            rt.raise("invalid optional member");
            Value::UNIT
        }
    }
    fn lrt_clone(rt, value: Value) -> Value {
        rt.gc.safepoint();
        let result = rt.gc.clone_graph(value);
        rt.checked(result)
    }
    fn lrt_closure(rt, address: *const u8, arity: u64, environment: Value) -> Value {
        rt.gc.alloc(Object::Closure { function: address, arity, environment })
    }
    fn lrt_closure_address(rt, closure: Value, expected: u64) -> *const u8 {
        if let Some(ObjRef::Closure { function, arity, .. }) = rt.gc.object(closure) && arity == expected { function }
        else { rt.raise("invalid callable"); std::ptr::null() }
    }
    fn lrt_closure_environment(rt, closure: Value) -> Value {
        if let Some(ObjRef::Closure { environment, .. }) = rt.gc.object(closure) { environment }
        else { rt.raise("invalid callable"); Value::UNIT }
    }
    fn lrt_handler_push_fn(rt, op: u64, handler: Value) -> Value {
        crate::ctl::push_fn_handler(rt, op, handler);
        Value::UNIT
    }
    fn lrt_handler_push_fn_frame(rt, entries: Value) -> Value {
        crate::ctl::push_fn_frame(rt, entries);
        Value::UNIT
    }
    fn lrt_handler_pop(rt) -> Value {
        crate::ctl::pop_handler_frame(rt);
        Value::UNIT
    }
    fn lrt_handler_enter_fn(rt, op: u64) -> Value {
        crate::ctl::enter_fn_handler(rt, op)
    }
    fn lrt_handler_leave_fn(rt) -> Value {
        crate::ctl::leave_fn_handler(rt);
        Value::UNIT
    }
    fn lrt_call_fn_handler0(rt, op: u64) -> Value {
        crate::ctl::call_fn_handler0(rt, op)
    }
    fn lrt_call_fn_handler1(rt, op: u64, a0: Value) -> Value {
        crate::ctl::call_fn_handler1(rt, op, a0)
    }
    fn lrt_call_fn_handler2(rt, op: u64, a0: Value, a1: Value) -> Value {
        crate::ctl::call_fn_handler2(rt, op, a0, a1)
    }
    fn lrt_with_ctl(rt, entries: Value, body_thunk: Value) -> Value {
        crate::ctl::with_ctl(rt, entries, body_thunk)
    }
    fn lrt_with_ctl_fast(rt, entries: Value, body_thunk: Value) -> Value {
        crate::ctl::with_ctl_fast(rt, entries, body_thunk)
    }
    fn lrt_perform_ctl(rt, op: u64, args: Value) -> Value {
        crate::ctl::perform_ctl(rt, op, args)
    }
    fn lrt_perform_ctl0(rt, op: u64) -> Value {
        crate::ctl::perform_ctl0(rt, op)
    }
    fn lrt_perform_ctl1(rt, op: u64, a0: Value) -> Value {
        crate::ctl::perform_ctl1(rt, op, a0)
    }
    fn lrt_perform_ctl2(rt, op: u64, a0: Value, a1: Value) -> Value {
        crate::ctl::perform_ctl2(rt, op, a0, a1)
    }
    fn lrt_resume_ctl(rt, k: Value, arg: Value) -> Value {
        crate::ctl::resume_ctl(rt, k, arg)
    }
    fn lrt_abort_ctl(rt, k: Value) -> Value {
        crate::ctl::abort_ctl(rt, k)
    }
    fn lrt_draft_begin(rt, base: Value) -> Value {
        let result = rt.gc.draft_begin(base);
        rt.checked(result)
    }
    fn lrt_draft_read(rt, draft: Value) -> Value {
        let result = rt.gc.draft_read(draft);
        rt.checked(result)
    }
    fn lrt_draft_write(rt, draft: Value, key: Value, value: Value) -> Value {
        match rt.gc.draft_read(draft) {
            Ok(copy) => store(rt, copy, key, value),
            Err(message) => rt.checked(Err(message)),
        }
    }
    fn lrt_draft_commit(rt, draft: Value) -> Value {
        let result = rt.gc.draft_commit(draft);
        rt.checked(result)
    }
    fn lrt_draft_abort(rt, draft: Value) -> Value {
        let result = rt.gc.draft_abort(draft).map(|()| Value::UNIT);
        rt.checked(result)
    }
    fn lrt_test_index(rt) -> Value {
        let idx = std::env::var("__TEST_INDEX")
            .ok()
            .and_then(|s| s.parse::<i64>().ok())
            .unwrap_or(0);
        rt.gc.int_i64(idx)
    }
}

fn math_unary(rt: &mut Runtime, value: Value, op: fn(f64) -> f64) -> Value {
    match rt.gc.object(value) {
        Some(ObjRef::F64(bits)) => rt.gc.alloc_f64(op(f64::from_bits(bits)).to_bits()),
        _ => {
            rt.raise("expected f64");
            Value::UNIT
        }
    }
}

fn math_binary(rt: &mut Runtime, a: Value, b: Value, op: fn(f64, f64) -> f64) -> Value {
    match (rt.gc.object(a), rt.gc.object(b)) {
        (Some(ObjRef::F64(ab)), Some(ObjRef::F64(bb))) => rt
            .gc
            .alloc_f64(op(f64::from_bits(ab), f64::from_bits(bb)).to_bits()),
        _ => {
            rt.raise("expected f64");
            Value::UNIT
        }
    }
}

fn float_to_int(rt: &mut Runtime, value: Value) -> Value {
    let number = match rt.gc.object(value) {
        Some(ObjRef::F64(bits)) => f64::from_bits(bits),
        _ => {
            rt.raise("expected f64");
            return Value::UNIT;
        }
    };
    if let Some(integer) = BigInt::from_f64(number.trunc()) {
        let payload = rt.gc.int(integer).into();
        text::option(&mut rt.gc, Some(payload))
    } else {
        Value::NONE
    }
}

fn numeric(rt: &mut Runtime, op: &str, a: Value, b: Value) -> Value {
    let result = rt.gc.binary(op, a, b);
    rt.checked(result)
}

fn unary(rt: &mut Runtime, op: &str, a: Value) -> Value {
    let result = rt.gc.unary(op, a);
    rt.checked(result)
}

fn print(rt: &mut Runtime, value: Value) -> Value {
    if let Some(ObjRef::Str(text)) = rt.gc.object(value) {
        let bytes = text.as_bytes();
        if let Some(buf) = &mut rt.stdout_capture {
            buf.extend_from_slice(bytes);
        } else {
            let mut stdout = std::io::stdout().lock();
            let _ = stdout.write_all(bytes).and_then(|()| stdout.flush());
        }
    }
    Value::UNIT
}

fn store(rt: &mut Runtime, target: Value, key: Value, value: Value) -> Value {
    let has_drafts = rt.gc.has_drafts != 0;
    let target = if has_drafts {
        rt.gc.draft_read(target).unwrap_or(target)
    } else {
        target
    };
    let value = if has_drafts {
        match rt.gc.draft_insertion(target, value) {
            Ok(value) => value,
            Err(message) => return rt.checked(Err(message)),
        }
    } else {
        value
    };
    match rt.gc.object(target) {
        Some(ObjRef::FloatArray(_)) => {
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key).and_then(|k| k.to_usize()));
            let Some(ObjRef::F64(bits)) = rt.gc.object(value) else {
                rt.raise("expected f64");
                return Value::UNIT;
            };
            let f = f64::from_bits(bits);
            if let Some(ObjMut::FloatArray(items)) = rt.gc.object_mut(target) {
                if let Some(slot) = index.and_then(|i| items.as_mut_slice().get_mut(i)) {
                    *slot = f;
                } else {
                    rt.raise("index out of bounds");
                }
            }
        }
        Some(
            ObjRef::Array(_)
            | ObjRef::Tuple(_)
            | ObjRef::Tag1 { .. }
            | ObjRef::Tag2 { .. }
            | ObjRef::TagN { .. },
        ) => {
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key).and_then(|k| k.to_usize()));
            match rt.gc.object_mut(target) {
                Some(ObjMut::Array(items)) => {
                    if let Some(slot) = index.and_then(|i| items.as_mut_slice().get_mut(i)) {
                        *slot = value;
                        rt.gc.write_barrier(target, value);
                    } else {
                        rt.raise("index out of bounds");
                    }
                }
                Some(ObjMut::Tuple(items) | ObjMut::TagN { values: items }) => {
                    if let Some(slot) = index.and_then(|i| items.get_mut(i)) {
                        *slot = value;
                        rt.gc.write_barrier(target, value);
                    } else {
                        rt.raise("index out of bounds");
                    }
                }
                Some(ObjMut::Tag1 { payload }) if index == Some(0) => {
                    *payload = value;
                    rt.gc.write_barrier(target, value);
                }
                Some(ObjMut::Tag2 { a, .. }) if index == Some(0) => {
                    *a = value;
                    rt.gc.write_barrier(target, value);
                }
                Some(ObjMut::Tag2 { b, .. }) if index == Some(1) => {
                    *b = value;
                    rt.gc.write_barrier(target, value);
                }
                _ => rt.raise("index out of bounds"),
            }
        }
        Some(ObjRef::Record { .. }) => {
            if !rt.gc.set_record_field(target, key, value) {
                rt.raise("invalid destination for object update");
            }
        }
        Some(ObjRef::Map(map)) => {
            let hash = rt.gc.bisim_hash(key);
            let existing = map.find_index(hash, |stored| rt.gc.equal(stored, key).unwrap_or(false));
            if let Some(ObjMut::Map(map)) = rt.gc.object_mut(target) {
                if let Some(slot) = existing.and_then(|idx| map.value_mut(idx)) {
                    *slot = value;
                    rt.gc.write_barrier(target, value);
                } else {
                    map.push_new(hash, key, value);
                    rt.gc.write_barrier(target, key);
                    rt.gc.write_barrier(target, value);
                }
            }
        }
        _ => rt.raise("invalid destination for object update"),
    }
    Value::UNIT
}

fn load(rt: &mut Runtime, target: Value, key: Value) -> Option<Value> {
    let has_drafts = rt.gc.has_drafts != 0;
    let target = if has_drafts {
        rt.gc.draft_read(target).unwrap_or(target)
    } else {
        target
    };
    let (slot, value) = match rt.gc.object(target)? {
        ObjRef::Record { shape, fields } => {
            let key_str = borrow_str(rt, key)?;
            let idx = rt.gc.record_field_index(shape, key_str)?;
            let value = fields.get(idx).copied()?;
            if rt.gc.record_field_kind(shape, idx) == FieldKind::RawF64 {
                return Some(rt.gc.alloc_f64(value.0));
            }
            if !has_drafts {
                return Some(value);
            }
            (DraftSlot::RecordSlot(idx), value)
        }
        ObjRef::FloatArray(values) => {
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key)?.to_usize())?;
            let f = *values.get(index)?;
            return Some(rt.gc.alloc_f64(f.to_bits()));
        }
        ObjRef::Array(values) | ObjRef::Tuple(values) | ObjRef::TagN { values, .. } => {
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key)?.to_usize())?;
            let value = values.get(index).copied()?;
            if !has_drafts {
                return Some(value);
            }
            (DraftSlot::Element(index), value)
        }
        ObjRef::Tag1 { payload, .. } => {
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key)?.to_usize())?;
            if index != 0 {
                return None;
            }
            let value = payload;
            if !has_drafts {
                return Some(value);
            }
            (DraftSlot::Element(0), value)
        }
        ObjRef::Tag2 { a, b, .. } => {
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key)?.to_usize())?;
            let value = match index {
                0 => a,
                1 => b,
                _ => return None,
            };
            if !has_drafts {
                return Some(value);
            }
            (DraftSlot::Element(index), value)
        }
        ObjRef::Map(map) => {
            let hash = rt.gc.bisim_hash(key);
            let index = map.find_index(hash, |stored| rt.gc.equal(stored, key).unwrap_or(false))?;
            let (_, value) = map.get_entry(index)?;
            if !has_drafts {
                return Some(value);
            }
            (DraftSlot::MapValue(index), value)
        }
        ObjRef::Str(text) => {
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key)?.to_usize())?;
            let item = text.scalar_at(index)?.to_string();
            return Some(rt.gc.alloc(Object::Str(RtStr::new(item))));
        }
        ObjRef::Bytes(bytes) => {
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key)?.to_usize())?;
            let byte = *bytes.get(index)?;
            return Some(rt.gc.int_i64(i64::from(byte)));
        }
        _ => return None,
    };
    rt.gc.draft_child(target, slot, value)
}

fn iter_at(rt: &mut Runtime, target: Value, position: Value) -> Option<Value> {
    let target = rt.gc.draft_read(target).unwrap_or(target);
    let Some(ObjRef::Map(map)) = rt.gc.object(target) else {
        return load(rt, target, position);
    };
    let index = rt.gc.integer(position)?.to_usize()?;
    let (key, value) = map.get_entry(index)?;
    rt.gc.pin(key);
    let value = rt.gc.draft_child(target, DraftSlot::MapValue(index), value);
    rt.gc.unpin(key);
    let value = value?;
    Some(rt.gc.alloc(Object::Tuple(vec![key, value])))
}

fn slice(
    rt: &mut Runtime,
    target: Value,
    start: Value,
    end: Value,
    inclusive: bool,
) -> Option<Value> {
    let target = rt.gc.draft_read(target).unwrap_or(target);
    let length = match rt.gc.object(target)? {
        ObjRef::Str(text) => text.scalar_len(),
        ObjRef::Bytes(bytes) => bytes.len(),
        ObjRef::Array(items) => items.len(),
        ObjRef::FloatArray(items) => items.len(),
        _ => return None,
    };
    let start = if start == Value::UNIT {
        0
    } else {
        rt.gc.integer(start)?.to_usize()?
    };
    let end = if end == Value::UNIT {
        length
    } else {
        rt.gc
            .integer(end)?
            .to_usize()?
            .checked_add(usize::from(inclusive))?
    };
    if start > end || end > length {
        return None;
    }
    let result = match rt.gc.object(target)? {
        ObjRef::Array(items) => {
            let mut values = items.get(start..end)?.to_vec();
            for (index, value) in values.iter_mut().enumerate() {
                *value = rt
                    .gc
                    .draft_child(target, DraftSlot::Element(start + index), *value)?;
            }
            return Some(rt.gc.alloc_array(values));
        }
        ObjRef::FloatArray(items) => {
            return Some(rt.gc.alloc_float_array(items.get(start..end)?.to_vec()));
        }
        ObjRef::Bytes(bytes) => {
            Object::Bytes(std::borrow::Cow::Owned(bytes.get(start..end)?.to_vec()))
        }
        ObjRef::Str(text) => Object::Str(RtStr::new(text.slice_scalars(start, end)?)),
        _ => return None,
    };
    Some(rt.gc.alloc(result))
}

pub fn symbols() -> Vec<(&'static str, *const u8)> {
    let mut symbols = RUNTIME_FNS.to_vec();
    symbols.extend([
        ("lrt_create", lrt_create as *const u8),
        ("lrt_finish", lrt_finish as *const u8),
    ]);
    symbols
}
