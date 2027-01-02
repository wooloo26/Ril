use std::fmt::Write as _;

use num_traits::ToPrimitive as _;

use crate::{GcRuntime, ObjRef, Value};

pub(crate) fn inspect_string(text: &str) -> String {
    let mut out = String::from("\"");
    for ch in text.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            '{' => out.push_str("{{"),
            '}' => out.push_str("}}"),
            ch if ch.is_control() => {
                let _ = write!(out, "\\u{{{:x}}}", u32::from(ch));
            }
            ch => out.push(ch),
        }
    }
    out.push('"');
    out
}

pub(crate) fn inspect_bytes(bytes: &[u8]) -> String {
    let mut out = String::from("bytes\"");
    for &byte in bytes {
        match byte {
            b'\\' => out.push_str("\\\\"),
            b'"' => out.push_str("\\\""),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0 => out.push_str("\\0"),
            b' '..=b'~' => out.push(char::from(byte)),
            _ => {
                let _ = write!(out, "\\x{byte:02x}");
            }
        }
    }
    out.push('"');
    out
}

pub(crate) fn str_at(gc: &GcRuntime, text: Value, index: Value) -> Option<u32> {
    let ObjRef::Str(text) = gc.object(text)? else {
        return None;
    };
    let index = gc.integer(index)?.to_usize()?;
    text.scalar_at(index).map(u32::from)
}

pub(crate) fn bytes(gc: &GcRuntime, values: Value) -> Option<Vec<u8>> {
    match gc.object(values)? {
        ObjRef::Array(values) => values
            .iter()
            .map(|&value| gc.integer(value)?.to_u8())
            .collect(),
        ObjRef::PackedArray(arr) => {
            if arr.elem_kind() == lang_abi::heap::PACKED_U8 {
                Some(arr.byte_slice().to_vec())
            } else {
                (0..arr.len()).map(|i| arr.get_i128(i)?.to_u8()).collect()
            }
        }
        ObjRef::Bytes(b) => Some(b.to_vec()),
        _ => None,
    }
}

pub(crate) fn option(gc: &mut GcRuntime, value: Option<Value>) -> Value {
    match value {
        Some(payload) => gc.alloc_tag1(crate::gc::TAG_SOME, payload),
        None => Value::NONE,
    }
}
