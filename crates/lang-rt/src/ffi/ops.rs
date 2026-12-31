use std::io::Write as _;

use num_bigint::BigInt;
use num_traits::{FromPrimitive as _, ToPrimitive as _};

use crate::{ObjRef, Object, RtStr, Runtime, Value, text};

use super::{borrow_str, raw_bytes, read_text};

crate::__define_runtime_functions! {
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
    fn lrt_box_u64(rt, value: u64) -> Value { rt.gc.int_u64(value) }
    fn lrt_unbox_u64(rt, value: Value) -> u64 {
        if let Some(n) = value.small_int()
            && n >= 0
        {
            return n as u64;
        }
        if let Some(u) = rt.gc.integer(value).and_then(|i| i.to_u64()) {
            return u;
        }
        rt.raise("expected U64");
        0
    }
    fn lrt_box_i64(rt, value: i64) -> Value { rt.gc.int_i64(value) }
    fn lrt_unbox_i64(rt, value: Value) -> i64 {
        if let Some(n) = value.small_int() {
            return n;
        }
        if let Some(i) = rt.gc.integer(value).and_then(|i| i.to_i64()) {
            return i;
        }
        rt.raise("expected I64");
        0
    }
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
    fn lrt_to_f32_raw(rt, value: Value) -> f32 {
        if let Some(number) = rt.gc.integer(value) {
            number.to_f32().unwrap_or_else(|| {
                if number.is_negative() {
                    f32::NEG_INFINITY
                } else {
                    f32::INFINITY
                }
            })
        } else {
            rt.raise("expected int");
            0.0
        }
    }
    fn lrt_to_f32(rt, value: Value) -> Value {
        if let Some(number) = rt.gc.integer(value) {
            let f = number.to_f32().unwrap_or_else(|| {
                if number.is_negative() {
                    f32::NEG_INFINITY
                } else {
                    f32::INFINITY
                }
            });
            Value::from_f32(f)
        } else {
            rt.raise("expected int");
            Value::UNIT
        }
    }
    fn lrt_f64_rem_raw(_rt, a: f64, b: f64) -> f64 { a % b }
    fn lrt_f32_rem_raw(_rt, a: f32, b: f32) -> f32 { a % b }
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
            _ => return rt.checked(Err("Float::parse requires str")),
        };
        let item = parsed.map(|v| rt.gc.alloc_f64(v.to_bits()));
        text::option(&mut rt.gc, item)
    }
    fn lrt_parse_f32(rt, text: Value) -> Value {
        let parsed = match borrow_str(rt, text) {
            Some(s) => {
                (!s.is_empty() && !s.as_bytes().iter().any(u8::is_ascii_whitespace))
                    .then(|| s.parse::<f32>().ok().filter(|v| v.is_finite()))
                    .flatten()
            }
            _ => return rt.checked(Err("Float::parse requires str")),
        };
        let item = parsed.map(Value::from_f32);
        text::option(&mut rt.gc, item)
    }
    fn lrt_parse_f64_raw(rt, value: Value) -> f64 {
        match borrow_str(rt, value) {
            Some(s) => (!s.is_empty() && !s.as_bytes().iter().any(u8::is_ascii_whitespace))
                .then(|| s.parse::<f64>().ok().filter(|v| v.is_finite()))
                .flatten()
                .unwrap_or(f64::NAN),
            None => {
                rt.raise("Float::parse requires str");
                f64::NAN
            }
        }
    }
    fn lrt_parse_f32_raw(rt, text: Value) -> f32 {
        match borrow_str(rt, text) {
            Some(s) => (!s.is_empty() && !s.as_bytes().iter().any(u8::is_ascii_whitespace))
                .then(|| s.parse::<f32>().ok().filter(|v| v.is_finite()))
                .flatten()
                .unwrap_or(f32::NAN),
            None => {
                rt.raise("Float::parse requires str");
                f32::NAN
            }
        }
    }
    fn lrt_parse_int_radix(rt, text: Value, radix: Value) -> Value {
        let Some(r) = rt.gc.integer(radix).and_then(|v| v.to_u32()) else {
            return rt.checked(Err("Int::parse invalid radix"));
        };
        if !(2..=36).contains(&r) {
            return rt.checked(Err("Int::parse radix out of range"));
        }
        let parsed = match borrow_str(rt, text) {
            Some(s) => parse_int_radix_str(s, r),
            None => return rt.checked(Err("Int::parse requires str")),
        };
        let item = parsed.map(|num| match num {
            ParsedInt::Small(n) => rt.gc.int_i64(n),
            ParsedInt::Big(b) => rt.gc.int(b).into(),
        });
        text::option(&mut rt.gc, item)
    }
    fn lrt_format_int_radix(rt, value: Value, radix: Value) -> Value {
        let Some(r) = rt.gc.integer(radix).and_then(|v| v.to_u32()) else {
            return rt.checked(Err("Int::format invalid radix"));
        };
        if !(2..=36).contains(&r) {
            return rt.checked(Err("Int::format radix out of range"));
        }
        let formatted = if let Some(n) = value.small_int() {
            format_i64_radix(n, r)
        } else if let Some(ObjRef::Int(big)) = rt.gc.object(value) {
            big.to_str_radix(r)
        } else {
            return rt.checked(Err("Int::format requires int"));
        };
        rt.gc.alloc(Object::Str(RtStr::new(formatted)))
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
    fn lrt_math_round_raw(_rt, value: f64) -> f64 { value.round() }
    fn lrt_math_pow_raw(_rt, a: f64, b: f64) -> f64 { a.powf(b) }
    fn lrt_math_exp_raw(_rt, value: f64) -> f64 { value.exp() }
    fn lrt_math_ln_raw(_rt, value: f64) -> f64 { value.ln() }
    fn lrt_math_sin_raw(_rt, value: f64) -> f64 { value.sin() }
    fn lrt_math_cos_raw(_rt, value: f64) -> f64 { value.cos() }
    fn lrt_math_tan_raw(_rt, value: f64) -> f64 { value.tan() }
    fn lrt_math_atan2_raw(_rt, y: f64, x: f64) -> f64 { y.atan2(x) }
    fn lrt_math_asin_raw(_rt, value: f64) -> f64 { value.asin() }
    fn lrt_math_acos_raw(_rt, value: f64) -> f64 { value.acos() }
    fn lrt_math_atan_raw(_rt, value: f64) -> f64 { value.atan() }
    fn lrt_math_log2_raw(_rt, value: f64) -> f64 { value.log2() }
    fn lrt_math_log10_raw(_rt, value: f64) -> f64 { value.log10() }
    fn lrt_math_hypot_raw(_rt, a: f64, b: f64) -> f64 { a.hypot(b) }
    fn lrt_math_sinh_raw(_rt, value: f64) -> f64 { value.sinh() }
    fn lrt_math_cosh_raw(_rt, value: f64) -> f64 { value.cosh() }
    fn lrt_math_tanh_raw(_rt, value: f64) -> f64 { value.tanh() }
    fn lrt_math_fma_raw(_rt, a: f64, b: f64, c: f64) -> f64 { a.mul_add(b, c) }
    fn lrt_math_round_f32_raw(_rt, value: f32) -> f32 { value.round() }
    fn lrt_math_pow_f32_raw(_rt, a: f32, b: f32) -> f32 { a.powf(b) }
    fn lrt_math_exp_f32_raw(_rt, value: f32) -> f32 { value.exp() }
    fn lrt_math_ln_f32_raw(_rt, value: f32) -> f32 { value.ln() }
    fn lrt_math_sin_f32_raw(_rt, value: f32) -> f32 { value.sin() }
    fn lrt_math_cos_f32_raw(_rt, value: f32) -> f32 { value.cos() }
    fn lrt_math_tan_f32_raw(_rt, value: f32) -> f32 { value.tan() }
    fn lrt_math_atan2_f32_raw(_rt, y: f32, x: f32) -> f32 { y.atan2(x) }
    fn lrt_math_asin_f32_raw(_rt, value: f32) -> f32 { value.asin() }
    fn lrt_math_acos_f32_raw(_rt, value: f32) -> f32 { value.acos() }
    fn lrt_math_atan_f32_raw(_rt, value: f32) -> f32 { value.atan() }
    fn lrt_math_log2_f32_raw(_rt, value: f32) -> f32 { value.log2() }
    fn lrt_math_log10_f32_raw(_rt, value: f32) -> f32 { value.log10() }
    fn lrt_math_hypot_f32_raw(_rt, a: f32, b: f32) -> f32 { a.hypot(b) }
    fn lrt_math_sinh_f32_raw(_rt, value: f32) -> f32 { value.sinh() }
    fn lrt_math_cosh_f32_raw(_rt, value: f32) -> f32 { value.cosh() }
    fn lrt_math_tanh_f32_raw(_rt, value: f32) -> f32 { value.tanh() }
    fn lrt_math_fma_f32_raw(_rt, a: f32, b: f32, c: f32) -> f32 { a.mul_add(b, c) }
    fn lrt_print(rt, value: Value) -> Value { print(rt, value) }
    fn lrt_panic(rt, message: Value) -> Value {
        let text = read_text(rt, message).unwrap_or_else(|message| message.into());
        rt.raise(text);
        Value::UNIT
    }
    fn lrt_panic_take(rt) -> Value {
        if let Some(message) = rt.take_panic() {
            rt.gc.alloc(Object::Str(RtStr::new(message)))
        } else {
            // Non-panic unwind (e.g. `UNWIND_OOM` or `UNWIND_EXIT`) stays armed and propagates.
            Value::UNIT
        }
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
            Some(ObjRef::PackedArray(arr)) => arr.len(),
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
        let parts = rt.gc.draft_read(parts).unwrap_or(parts);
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
                out.push_str(s.as_str());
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
    fn lrt_bytes_eq(rt, left: Value, right: Value) -> Value {
        if left == right {
            return Value::boolean(true);
        }
        let eq = match (rt.gc.object(left), rt.gc.object(right)) {
            (Some(ObjRef::Str(a)), Some(ObjRef::Str(b))) => a.as_bytes() == b.as_bytes(),
            (Some(ObjRef::Bytes(a)), Some(ObjRef::Bytes(b))) => a == b,
            _ => false,
        };
        Value::boolean(eq)
    }
    fn lrt_bytes_cmp(rt, left: Value, right: Value) -> Value {
        let ord: i64 = if left == right {
            0
        } else {
            let ordering = match (rt.gc.object(left), rt.gc.object(right)) {
                (Some(ObjRef::Str(a)), Some(ObjRef::Str(b))) => a.as_bytes().cmp(b.as_bytes()),
                (Some(ObjRef::Bytes(a)), Some(ObjRef::Bytes(b))) => a.cmp(b),
                _ => std::cmp::Ordering::Equal,
            };
            match ordering {
                std::cmp::Ordering::Less => -1,
                std::cmp::Ordering::Equal => 0,
                std::cmp::Ordering::Greater => 1,
            }
        };
        Value::from_small_int(ord).unwrap_or(Value::UNIT)
    }
    fn lrt_str_ends_with(rt, value: Value, suffix: Value) -> Value {
        let test = match (borrow_str(rt, value), borrow_str(rt, suffix)) {
            (Some(text), Some(suffix)) => Ok(Value::boolean(text.ends_with(suffix))),
            _ => Err("expected str"),
        };
        rt.checked(test)
    }
    fn lrt_str_contains(rt, value: Value, needle: Value) -> Value {
        let test = match (borrow_str(rt, value), borrow_str(rt, needle)) {
            (Some(text), Some(needle)) => Ok(Value::boolean(text.contains(needle))),
            _ => Err("expected str"),
        };
        rt.checked(test)
    }
    fn lrt_str_index_of(rt, value: Value, needle: Value) -> Value {
        let found = match (rt.gc.object(value), borrow_str(rt, needle)) {
            (Some(ObjRef::Str(text)), Some(needle)) => text.as_str().find(needle).map(|byte_idx| {
                if text.is_ascii() {
                    byte_idx
                } else {
                    text.as_str()
                        .get(..byte_idx)
                        .map_or(0, |prefix| prefix.chars().count())
                }
            }),
            _ => return rt.checked(Err("expected str")),
        };
        let item = found.map(|idx| rt.gc.int_i64(idx as i64));
        text::option(&mut rt.gc, item)
    }
    fn lrt_str_last_index_of(rt, value: Value, needle: Value) -> Value {
        let found = match (rt.gc.object(value), borrow_str(rt, needle)) {
            (Some(ObjRef::Str(text)), Some(needle)) => text.as_str().rfind(needle).map(|byte_idx| {
                if text.is_ascii() {
                    byte_idx
                } else {
                    text.as_str()
                        .get(..byte_idx)
                        .map_or(0, |prefix| prefix.chars().count())
                }
            }),
            _ => return rt.checked(Err("expected str")),
        };
        let item = found.map(|idx| rt.gc.int_i64(idx as i64));
        text::option(&mut rt.gc, item)
    }
    fn lrt_str_index_of_raw(rt, value: Value, needle: Value) -> Value {
        let found = match (rt.gc.object(value), borrow_str(rt, needle)) {
            (Some(ObjRef::Str(text)), Some(needle)) => text.as_str().find(needle).map(|byte_idx| {
                if text.is_ascii() {
                    byte_idx
                } else {
                    text.as_str()
                        .get(..byte_idx)
                        .map_or(0, |prefix| prefix.chars().count())
                }
            }),
            _ => return rt.checked(Err("expected str")),
        };
        rt.gc.int_i64(found.map_or(-1, |idx| idx as i64))
    }
    fn lrt_str_last_index_of_raw(rt, value: Value, needle: Value) -> Value {
        let found = match (rt.gc.object(value), borrow_str(rt, needle)) {
            (Some(ObjRef::Str(text)), Some(needle)) => text.as_str().rfind(needle).map(|byte_idx| {
                if text.is_ascii() {
                    byte_idx
                } else {
                    text.as_str()
                        .get(..byte_idx)
                        .map_or(0, |prefix| prefix.chars().count())
                }
            }),
            _ => return rt.checked(Err("expected str")),
        };
        rt.gc.int_i64(found.map_or(-1, |idx| idx as i64))
    }
    fn lrt_str_trim(rt, value: Value) -> Value {
        let trimmed = match borrow_str(rt, value) {
            Some(text) => {
                let t = text.trim();
                if t.len() == text.len() {
                    return value;
                }
                t.to_owned()
            }
            None => return rt.checked(Err("expected str")),
        };
        rt.gc.alloc(Object::Str(RtStr::new(trimmed)))
    }
    fn lrt_str_trim_start(rt, value: Value) -> Value {
        let trimmed = match borrow_str(rt, value) {
            Some(text) => {
                let t = text.trim_start();
                if t.len() == text.len() {
                    return value;
                }
                t.to_owned()
            }
            None => return rt.checked(Err("expected str")),
        };
        rt.gc.alloc(Object::Str(RtStr::new(trimmed)))
    }
    fn lrt_str_trim_end(rt, value: Value) -> Value {
        let trimmed = match borrow_str(rt, value) {
            Some(text) => {
                let t = text.trim_end();
                if t.len() == text.len() {
                    return value;
                }
                t.to_owned()
            }
            None => return rt.checked(Err("expected str")),
        };
        rt.gc.alloc(Object::Str(RtStr::new(trimmed)))
    }
    fn lrt_str_split(rt, value: Value, sep: Value) -> Value {
        let parts: Vec<String> = match (borrow_str(rt, value), borrow_str(rt, sep)) {
            (Some(text), Some(sep)) => text.split(sep).map(str::to_owned).collect(),
            _ => return rt.checked(Err("expected str")),
        };
        let out = rt.gc.alloc_array(Vec::with_capacity(parts.len()));
        rt.gc.pin(out);
        for part in parts {
            let item = rt.gc.alloc(Object::Str(RtStr::new(part)));
            if let Some(crate::gc::ObjMut::Array(items)) = rt.gc.object_mut(out) {
                items.push(item);
                rt.gc.write_barrier(out, item);
            }
        }
        rt.gc.unpin(out);
        out
    }
    fn lrt_str_replace(rt, value: Value, from: Value, to: Value) -> Value {
        let replaced = match (borrow_str(rt, value), borrow_str(rt, from), borrow_str(rt, to)) {
            (Some(text), Some(from), Some(to)) => text.replace(from, to),
            _ => return rt.checked(Err("expected str")),
        };
        rt.gc.alloc(Object::Str(RtStr::new(replaced)))
    }
    fn lrt_str_join(rt, parts: Value, sep: Value) -> Value {
        let parts = rt.gc.draft_read(parts).unwrap_or(parts);
        let Some(sep_str) = borrow_str(rt, sep) else {
            return rt.checked(Err("expected str"));
        };
        let Some(ObjRef::Array(items)) = rt.gc.object(parts) else {
            return rt.checked(Err("String::join requires an array"));
        };
        if items.is_empty() {
            return rt.gc.alloc(Object::Str(RtStr::new(String::new())));
        }
        let mut total_len = sep_str.len().saturating_mul(items.len().saturating_sub(1));
        for &item in items {
            match rt.gc.object(item) {
                Some(ObjRef::Str(s)) => total_len = total_len.saturating_add(s.len()),
                _ => return rt.checked(Err("expected str")),
            }
        }
        let mut out = String::with_capacity(total_len);
        for (i, &item) in items.iter().enumerate() {
            if i > 0 {
                out.push_str(sep_str);
            }
            if let Some(ObjRef::Str(s)) = rt.gc.object(item) {
                out.push_str(s.as_str());
            }
        }
        rt.gc.alloc(Object::Str(RtStr::new(out)))
    }
    fn lrt_str_repeat(rt, value: Value, count: Value) -> Value {
        let Some(n) = rt.gc.integer(count).and_then(|v| v.to_usize()) else {
            return rt.checked(Err("String::repeat count out of range"));
        };
        let repeated = match borrow_str(rt, value) {
            Some(text) => {
                if n == 0 || text.is_empty() {
                    String::new()
                } else if n == 1 {
                    return value;
                } else if text.len().checked_mul(n).is_none_or(|sz| sz > 1 << 30) {
                    return rt.checked(Err("String::repeat size overflow"));
                } else {
                    text.repeat(n)
                }
            }
            None => return rt.checked(Err("expected str")),
        };
        rt.gc.alloc(Object::Str(RtStr::new(repeated)))
    }
    fn lrt_str_to_ascii_lower(rt, value: Value) -> Value {
        let lowered = match borrow_str(rt, value) {
            Some(text) => text.to_ascii_lowercase(),
            None => return rt.checked(Err("expected str")),
        };
        rt.gc.alloc(Object::Str(RtStr::new(lowered)))
    }
    fn lrt_str_to_ascii_upper(rt, value: Value) -> Value {
        let uppered = match borrow_str(rt, value) {
            Some(text) => text.to_ascii_uppercase(),
            None => return rt.checked(Err("expected str")),
        };
        rt.gc.alloc(Object::Str(RtStr::new(uppered)))
    }
    fn lrt_str_scalars(rt, value: Value) -> Value {
        let cps: Vec<u32> = match borrow_str(rt, value) {
            Some(text) => text.chars().map(u32::from).collect(),
            None => return rt.checked(Err("expected str")),
        };
        let vals: Vec<Value> = cps
            .into_iter()
            .map(|cp| rt.gc.int_i64(i64::from(cp)))
            .collect();
        rt.gc.alloc_array(vals)
    }
    fn lrt_str_from_scalars(rt, values: Value) -> Value {
        let values = rt.gc.draft_read(values).unwrap_or(values);
        let mut out = String::new();
        match rt.gc.object(values) {
            Some(ObjRef::Array(items)) => {
                out.reserve(items.len());
                for &item in items {
                    let Some(ch) = rt.gc.integer(item).and_then(|v| v.to_u32()).and_then(char::from_u32) else {
                        return Value::NONE;
                    };
                    out.push(ch);
                }
            }
            Some(ObjRef::PackedArray(arr)) => {
                out.reserve(arr.len());
                for i in 0..arr.len() {
                    let Some(ch) = arr.get_i128(i).and_then(|v| u32::try_from(v).ok()).and_then(char::from_u32) else {
                        return Value::NONE;
                    };
                    out.push(ch);
                }
            }
            _ => return rt.checked(Err("String::from_scalars requires an array")),
        }
        let s = rt.gc.alloc(Object::Str(RtStr::new(out)));
        text::option(&mut rt.gc, Some(s))
    }
    fn lrt_str_at(rt, value: Value, index: Value) -> Value {
        let Some(item) = text::str_at(&rt.gc, value, index) else {
            rt.raise("index out of bounds");
            return Value::UNIT;
        };
        rt.gc.int_i64(i64::from(item))
    }
    fn lrt_bytes_from_array(rt, values: Value) -> Value {
        let values = rt.gc.draft_read(values).unwrap_or(values);
        let result = text::bytes(&rt.gc, values)
            .map(|bytes| rt.gc.alloc(Object::Bytes(std::borrow::Cow::Owned(bytes))));
        text::option(&mut rt.gc, result)
    }
    fn lrt_bytes_from_u8(rt, values: Value) -> Value {
        let values = rt.gc.draft_read(values).unwrap_or(values);
        let Some(bytes) = text::bytes(&rt.gc, values) else {
            return rt.checked(Err("Bytes::from_u8_slice requires a U8 slice"));
        };
        rt.gc.alloc(Object::Bytes(std::borrow::Cow::Owned(bytes)))
    }
    fn lrt_bytes_copy_slice(rt, dst: Value, dst_off: Value, src: Value, src_off: Value, count: Value) -> Value {
        let dst = rt.gc.draft_read(dst).unwrap_or(dst);
        let src = rt.gc.draft_read(src).unwrap_or(src);
        let (Some(doff), Some(soff), Some(cnt)) = (
            rt.gc.integer(dst_off).and_then(|v| v.to_usize()),
            rt.gc.integer(src_off).and_then(|v| v.to_usize()),
            rt.gc.integer(count).and_then(|v| v.to_usize()),
        ) else {
            rt.raise("Bytes::copy_slice offset or count out of bounds");
            return Value::UNIT;
        };
        if cnt == 0 {
            return Value::UNIT;
        }
        if (src.0 & 1) == 0
            && let Some(ObjRef::Bytes(slice)) = rt.gc.object(src)
        {
            let Some(sub) = soff.checked_add(cnt).and_then(|end| slice.get(soff..end)) else {
                rt.raise("Bytes::copy_slice source range out of bounds");
                return Value::UNIT;
            };
            let copied = sub.to_vec();
            if !lang_rt_core::sys_copy_bytes_into_dst_at(dst.0, doff, &copied) {
                rt.raise("Bytes::copy_slice destination range out of bounds");
            }
            return Value::UNIT;
        }
        if !lang_rt_core::sys_bytes_copy_slice(
            dst.0,
            rt.gc.int_i64(doff as i64).0,
            src.0,
            rt.gc.int_i64(soff as i64).0,
            rt.gc.int_i64(cnt as i64).0,
        ) {
            rt.raise("Bytes::copy_slice out of bounds");
        }
        Value::UNIT
    }
    fn lrt_bytes_from_slice(rt, src: Value, offset: Value, count: Value) -> Value {
        let src = rt.gc.draft_read(src).unwrap_or(src);
        let (Some(off), Some(cnt)) = (
            rt.gc.integer(offset).and_then(|v| v.to_usize()),
            rt.gc.integer(count).and_then(|v| v.to_usize()),
        ) else {
            rt.raise("Bytes::from_slice offset or count out of bounds");
            return Value::UNIT;
        };
        let Some(bytes) = extract_byte_seq_range(rt, src, off, cnt) else {
            rt.raise("Bytes::from_slice range out of bounds");
            return Value::UNIT;
        };
        rt.gc.alloc(Object::Bytes(std::borrow::Cow::Owned(bytes)))
    }
    fn lrt_bytes_extend_slice(rt, dst: Value, src: Value, offset: Value, count: Value) -> Value {
        let dst = rt.gc.draft_read(dst).unwrap_or(dst);
        let src = rt.gc.draft_read(src).unwrap_or(src);
        let (Some(off), Some(cnt)) = (
            rt.gc.integer(offset).and_then(|v| v.to_usize()),
            rt.gc.integer(count).and_then(|v| v.to_usize()),
        ) else {
            rt.raise("Bytes::extend_slice offset or count out of bounds");
            return Value::UNIT;
        };
        if cnt == 0 {
            return Value::UNIT;
        }
        let Some(bytes) = extract_byte_seq_range(rt, src, off, cnt) else {
            rt.raise("Bytes::extend_slice source range out of bounds");
            return Value::UNIT;
        };
        extend_u8_array(rt, dst, &bytes);
        Value::UNIT
    }
    fn lrt_bytes_extend_str(rt, dst: Value, text: Value) -> Value {
        let dst = rt.gc.draft_read(dst).unwrap_or(dst);
        let Some(bytes) = borrow_str(rt, text).map(|s| s.as_bytes().to_vec()) else {
            return rt.checked(Err("expected str"));
        };
        if !bytes.is_empty() {
            extend_u8_array(rt, dst, &bytes);
        }
        Value::UNIT
    }
    fn lrt_bytes_concat_all(rt, parts: Value) -> Value {
        let parts = rt.gc.draft_read(parts).unwrap_or(parts);
        let Some(ObjRef::Array(items)) = rt.gc.object(parts) else {
            return rt.checked(Err("Bytes::concat_all requires an array"));
        };
        let mut total_len = 0usize;
        for &item in items {
            match rt.gc.object(item) {
                Some(ObjRef::Bytes(b)) => total_len = total_len.saturating_add(b.len()),
                _ => return rt.checked(Err("expected bytes")),
            }
        }
        let mut out = Vec::with_capacity(total_len);
        for &item in items {
            if let Some(ObjRef::Bytes(b)) = rt.gc.object(item) {
                out.extend_from_slice(b);
            }
        }
        rt.gc.alloc(Object::Bytes(std::borrow::Cow::Owned(out)))
    }
    fn lrt_bytes_slice_utf8(rt, data: Value, lo: Value, hi: Value) -> Value {
        let decoded = match rt.gc.object(data) {
            Some(ObjRef::Bytes(hay)) => rt
                .gc
                .integer(lo)
                .and_then(|v| v.to_usize())
                .zip(rt.gc.integer(hi).and_then(|v| v.to_usize()))
                .and_then(|(start, end)| hay.get(start..end))
                .and_then(|slice| std::str::from_utf8(slice).ok())
                .unwrap_or("")
                .to_owned(),
            _ => return rt.checked(Err("expected bytes")),
        };
        rt.gc.alloc(Object::Str(RtStr::new(decoded)))
    }
    fn lrt_bytes_to_hex(rt, data: Value) -> Value {
        let hex = match rt.gc.object(data) {
            Some(ObjRef::Bytes(raw)) => {
                let mut out = String::with_capacity(raw.len() * 2);
                for &b in raw {
                    out.push(hex_nibble(b >> 4));
                    out.push(hex_nibble(b & 0x0F));
                }
                out
            }
            _ => return rt.checked(Err("expected bytes")),
        };
        rt.gc.alloc(Object::Str(RtStr::new(hex)))
    }
    fn lrt_bytes_from_hex(rt, hex: Value) -> Value {
        let parsed = match borrow_str(rt, hex) {
            Some(text) => parse_hex_bytes(text),
            None => return rt.checked(Err("expected str")),
        };
        let item = parsed.map(|bytes| rt.gc.alloc(Object::Bytes(std::borrow::Cow::Owned(bytes))));
        text::option(&mut rt.gc, item)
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

fn parse_hex_bytes(text: &str) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(text.len() / 2);
    let mut hi: Option<u8> = None;
    for b in text.bytes() {
        if b == b' ' || matches!(b, b'\t'..=b'\r') {
            continue;
        }
        let v = match b {
            b'0'..=b'9' => b - b'0',
            b'A'..=b'F' => b - b'A' + 10,
            b'a'..=b'f' => b - b'a' + 10,
            _ => return None,
        };
        match hi.take() {
            None => hi = Some(v),
            Some(prev) => out.push((prev << 4) | v),
        }
    }
    if hi.is_some() { None } else { Some(out) }
}

enum ParsedInt {
    Small(i64),
    Big(BigInt),
}

fn parse_int_radix_str(text: &str, radix: u32) -> Option<ParsedInt> {
    let bytes = text.as_bytes();
    let (&first, rest) = bytes.split_first()?;
    let (neg, digits) = match first {
        b'-' => (true, rest),
        b'+' => (false, rest),
        _ => (false, bytes),
    };
    if digits.is_empty() {
        return None;
    }
    for &b in digits {
        let d = match b {
            b'0'..=b'9' => u32::from(b - b'0'),
            b'A'..=b'Z' => u32::from(b - b'A' + 10),
            b'a'..=b'z' => u32::from(b - b'a' + 10),
            _ => return None,
        };
        if d >= radix {
            return None;
        }
    }
    if digits.len() <= 12 {
        let mut acc: i64 = 0;
        let r = i64::from(radix);
        for &b in digits {
            let d = match b {
                b'0'..=b'9' => i64::from(b - b'0'),
                b'A'..=b'Z' => i64::from(b - b'A' + 10),
                b'a'..=b'z' => i64::from(b - b'a' + 10),
                _ => return None,
            };
            acc = acc * r + d;
        }
        return Some(ParsedInt::Small(if neg { -acc } else { acc }));
    }
    let big = BigInt::parse_bytes(digits, radix)?;
    Some(ParsedInt::Big(if neg { -big } else { big }))
}

fn hex_nibble(n: u8) -> char {
    char::from(if n < 10 { b'0' + n } else { b'a' + (n - 10) })
}

fn format_i64_radix(value: i64, radix: u32) -> String {
    if value == 0 {
        return "0".to_owned();
    }
    let neg = value < 0;
    let mut n = value.unsigned_abs();
    let r = u64::from(radix);
    let mut digits = Vec::with_capacity(65);
    while n > 0 {
        let rem = (n % r) as u8;
        digits.push(if rem < 10 {
            b'0' + rem
        } else {
            b'a' + (rem - 10)
        });
        n /= r;
    }
    if neg {
        digits.push(b'-');
    }
    digits.reverse();
    String::from_utf8(digits).unwrap_or_else(|_| "0".to_owned())
}

fn extract_byte_seq_range(rt: &Runtime, src: Value, off: usize, cnt: usize) -> Option<Vec<u8>> {
    if cnt == 0 {
        return Some(Vec::new());
    }
    if (src.0 & 1) == 0
        && let Some(ObjRef::Bytes(slice)) = rt.gc.object(src)
    {
        return off
            .checked_add(cnt)
            .and_then(|end| slice.get(off..end))
            .map(|s| s.to_vec());
    }
    let mut out = vec![0u8; cnt];
    if lang_rt_core::sys_read_byte_seq_range(src.0, off, &mut out) {
        Some(out)
    } else {
        None
    }
}

#[allow(
    unsafe_code,
    reason = "checks FLAG_SLICE_VIEW before extending a mutable U8 array"
)]
fn extend_u8_array(rt: &mut Runtime, dst: Value, bytes: &[u8]) {
    if let Some(p) = dst.as_ptr() {
        // SAFETY: live heap or stack-view array header.
        let flags = unsafe { std::ptr::read(&raw const (*p).flags) };
        if (flags & lang_abi::heap::FLAG_SLICE_VIEW) != 0 {
            rt.raise("cannot resize a fixed split slice view");
            return;
        }
    }
    match rt.gc.object_mut(dst) {
        Some(crate::gc::ObjMut::PackedArray(arr))
            if arr.elem_kind() == lang_abi::heap::PACKED_U8 =>
        {
            if !arr.extend_u8_slice(bytes) {
                rt.raise("arena out of memory");
            }
        }
        Some(crate::gc::ObjMut::Array(items)) => {
            for &b in bytes {
                items.push(Value(
                    ((i64::from(b) as u64) << 1) | lang_abi::value::SMALL_INT_TAG,
                ));
            }
        }
        _ => rt.raise("Bytes::Builder requires a mutable []U8 buffer"),
    }
}
