use lang_hir::{DefinitionId, Intrinsic};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, ExprId, StmtKind, Type, TypeDefinition, Variant};
use num_bigint::BigInt;
use num_traits::{FromPrimitive, Signed, ToPrimitive};

use super::{Budget, Eval, Frame, Phase, Signal, defect, integer, none, nonstatic};
use crate::{
    Adt, AdtKind, Ty, Value,
    check::{Checker, Env},
};

pub(super) fn eval_text(intrinsic: Intrinsic, args: &[Value], span: Span) -> Option<Eval> {
    use Intrinsic::*;
    let option = |value: Option<Value>| {
        value.map_or_else(none, |value| Value::Tag("Some".into(), vec![value]))
    };
    Some(match (intrinsic, args) {
        (StringAt, [Value::Str(text), Value::Int(index)]) => index
            .to_usize()
            .and_then(|index| {
                if text.is_ascii() {
                    text.as_bytes().get(index).copied().map(char::from)
                } else {
                    text.chars().nth(index)
                }
            })
            .map(|scalar| Value::Int(u32::from(scalar).into()))
            .ok_or_else(|| defect(span, "static String::scalar_at index is out of bounds")),
        (BytesFromArray, [Value::Array(items)]) => {
            let bytes = items
                .iter()
                .map(|value| match value.as_ref() {
                    Value::Int(value) => value.to_u8(),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>();
            Ok(option(bytes.map(Value::Bytes)))
        }
        (BytesFromArray, [Value::Bytes(raw)]) => Ok(option(Some(Value::Bytes(raw.clone())))),
        (BytesFromU8, [Value::Array(items)]) => {
            let Some(bytes) = items
                .iter()
                .map(|value| match value.as_ref() {
                    Value::Int(value) => value.to_u8(),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
            else {
                return Some(Err(defect(
                    span,
                    "static Bytes::from_u8_slice element out of U8 range",
                )));
            };
            Ok(Value::Bytes(bytes))
        }
        (BytesFromU8, [Value::Bytes(raw)]) => Ok(Value::Bytes(raw.clone())),
        (BytesFromSlice, [src, Value::Int(off_i), Value::Int(cnt_i)]) => {
            let (Some(off), Some(cnt)) = (off_i.to_usize(), cnt_i.to_usize()) else {
                return Some(Err(defect(
                    span,
                    "static Bytes::from_slice offset/count out of range",
                )));
            };
            let Some(end) = off.checked_add(cnt) else {
                return Some(Err(defect(span, "static Bytes::from_slice range overflow")));
            };
            let raw = match src {
                Value::Bytes(b) => match b.get(off..end) {
                    Some(sub) => sub.to_vec(),
                    None => {
                        return Some(Err(defect(
                            span,
                            "static Bytes::from_slice range out of bounds",
                        )));
                    }
                },
                Value::Array(items) => {
                    let values = items.as_values();
                    let Some(sub) = values.get(off..end) else {
                        return Some(Err(defect(
                            span,
                            "static Bytes::from_slice range out of bounds",
                        )));
                    };
                    let Some(bytes) = sub
                        .iter()
                        .map(|v| match v {
                            Value::Int(n) => n.to_u8(),
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()
                    else {
                        return Some(Err(defect(
                            span,
                            "static Bytes::from_slice element out of U8 range",
                        )));
                    };
                    bytes
                }
                _ => {
                    return Some(Err(defect(
                        span,
                        "static Bytes::from_slice requires a byte sequence",
                    )));
                }
            };
            Ok(Value::Bytes(raw))
        }
        (StringEncodeUtf8, [Value::Str(text)]) => Ok(Value::Bytes(text.as_bytes().to_vec())),
        (StringDecodeUtf8, [Value::Bytes(bytes)]) => Ok(option(
            std::str::from_utf8(bytes)
                .ok()
                .map(|text| Value::Str(text.to_owned())),
        )),
        (StringStartsWith, [Value::Str(text), Value::Str(prefix)]) => {
            Ok(Value::Bool(text.starts_with(prefix.as_str())))
        }
        (StringEndsWith, [Value::Str(text), Value::Str(suffix)]) => {
            Ok(Value::Bool(text.ends_with(suffix.as_str())))
        }
        (StringContains, [Value::Str(text), Value::Str(needle)]) => {
            Ok(Value::Bool(text.contains(needle.as_str())))
        }
        (StringIndexOfRaw, [Value::Str(text), Value::Str(needle)]) => {
            let found = text.find(needle.as_str()).map(|byte_idx| {
                if text.is_ascii() {
                    byte_idx as i64
                } else {
                    text.get(..byte_idx)
                        .map_or(0, |prefix| prefix.chars().count()) as i64
                }
            });
            Ok(Value::Int(BigInt::from(found.unwrap_or(-1))))
        }
        (StringLastIndexOfRaw, [Value::Str(text), Value::Str(needle)]) => {
            let found = text.rfind(needle.as_str()).map(|byte_idx| {
                if text.is_ascii() {
                    byte_idx as i64
                } else {
                    text.get(..byte_idx)
                        .map_or(0, |prefix| prefix.chars().count()) as i64
                }
            });
            Ok(Value::Int(BigInt::from(found.unwrap_or(-1))))
        }
        (StringTrim, [Value::Str(text)]) => Ok(Value::Str(text.trim().to_owned())),
        (StringTrimStart, [Value::Str(text)]) => Ok(Value::Str(text.trim_start().to_owned())),
        (StringTrimEnd, [Value::Str(text)]) => Ok(Value::Str(text.trim_end().to_owned())),
        (StringSplit, [Value::Str(text), Value::Str(sep)]) => Ok(Value::Array(
            text.split(sep.as_str())
                .map(|part| Value::Str(part.to_owned()))
                .collect(),
        )),
        (StringReplace, [Value::Str(text), Value::Str(from), Value::Str(to)]) => {
            Ok(Value::Str(text.replace(from.as_str(), to.as_str())))
        }
        (StringJoin, [Value::Array(items), Value::Str(sep)]) => {
            let mut out = String::new();
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push_str(sep);
                }
                let Value::Str(part) = item.as_ref() else {
                    return Some(Err(defect(span, "static String::join requires []str")));
                };
                out.push_str(part);
            }
            Ok(Value::Str(out))
        }
        (StringRepeat, [Value::Str(text), Value::Int(count)]) => {
            let Some(n) = count.to_usize() else {
                return Some(Err(defect(
                    span,
                    "static String::repeat count out of range",
                )));
            };
            if text.len().checked_mul(n).is_none_or(|sz| sz > 1 << 24) {
                return Some(Err(defect(span, "static String::repeat size overflow")));
            }
            Ok(Value::Str(text.repeat(n)))
        }
        (StringToAsciiLower, [Value::Str(text)]) => Ok(Value::Str(text.to_ascii_lowercase())),
        (StringToAsciiUpper, [Value::Str(text)]) => Ok(Value::Str(text.to_ascii_uppercase())),
        (StringScalars, [Value::Str(text)]) => Ok(Value::Array(
            text.chars()
                .map(|ch| Value::Int(u32::from(ch).into()))
                .collect(),
        )),
        (StringFromScalars, [Value::Array(items)]) => {
            let mut out = String::with_capacity(items.len());
            for item in items.iter() {
                let Value::Int(n) = item.as_ref() else {
                    return Some(Ok(none()));
                };
                let Some(ch) = n.to_u32().and_then(char::from_u32) else {
                    return Some(Ok(none()));
                };
                out.push(ch);
            }
            Ok(option(Some(Value::Str(out))))
        }
        (BytesConcatAll, [Value::Array(items)]) => {
            let mut out = Vec::new();
            for item in items.iter() {
                let Value::Bytes(part) = item.as_ref() else {
                    return Some(Err(defect(
                        span,
                        "static Bytes::concat_all requires []bytes",
                    )));
                };
                out.extend_from_slice(part);
            }
            Ok(Value::Bytes(out))
        }
        (BytesToHex, [Value::Bytes(data)]) => {
            let hex_nibble = |n: u8| char::from(if n < 10 { b'0' + n } else { b'a' + (n - 10) });
            let mut out = String::with_capacity(data.len() * 2);
            for &b in data {
                out.push(hex_nibble(b >> 4));
                out.push(hex_nibble(b & 0x0F));
            }
            Ok(Value::Str(out))
        }
        (BytesFromHex, [Value::Str(hex)]) => {
            let mut out = Vec::with_capacity(hex.len() / 2);
            let mut hi: Option<u8> = None;
            let mut valid = true;
            for b in hex.bytes() {
                if b == b' ' || matches!(b, b'\t'..=b'\r') {
                    continue;
                }
                let v = match b {
                    b'0'..=b'9' => b - b'0',
                    b'A'..=b'F' => b - b'A' + 10,
                    b'a'..=b'f' => b - b'a' + 10,
                    _ => {
                        valid = false;
                        break;
                    }
                };
                match hi.take() {
                    None => hi = Some(v),
                    Some(prev) => out.push((prev << 4) | v),
                }
            }
            Ok(option((valid && hi.is_none()).then_some(Value::Bytes(out))))
        }
        (NumericF32ToF64, [Value::F32(bits)]) => {
            Ok(Value::F64(f64::from(f32::from_bits(*bits)).to_bits()))
        }
        (NumericF64ToF32, [Value::F64(bits)]) => {
            Ok(Value::F32((f64::from_bits(*bits) as f32).to_bits()))
        }
        (NumericF32ToBits, [Value::F32(bits)]) => Ok(Value::Int(BigInt::from(*bits))),
        (NumericF32FromBits, [Value::Int(n)]) => {
            let Some(bits) = n.to_u32() else {
                return Some(Err(defect(span, "Float::from_bits_u32 requires U32")));
            };
            Ok(Value::F32(bits))
        }
        (NumericF64ToBits, [Value::F64(bits)]) => Ok(Value::Int(BigInt::from(*bits))),
        (NumericF64FromBits, [Value::Int(n)]) => {
            let Some(bits) = n.to_u64() else {
                return Some(Err(defect(span, "Float::from_bits_u64 requires U64")));
            };
            Ok(Value::F64(bits))
        }
        (FloatParseF64Raw, [Value::Str(text)]) => {
            let v = (!text.is_empty() && !text.as_bytes().iter().any(u8::is_ascii_whitespace))
                .then(|| text.parse::<f64>().ok().filter(|v| v.is_finite()))
                .flatten()
                .unwrap_or(f64::NAN);
            Ok(Value::F64(v.to_bits()))
        }
        (FloatParseF32Raw, [Value::Str(text)]) => {
            let v = (!text.is_empty() && !text.as_bytes().iter().any(u8::is_ascii_whitespace))
                .then(|| text.parse::<f32>().ok().filter(|v| v.is_finite()))
                .flatten()
                .unwrap_or(f32::NAN);
            Ok(Value::F32(v.to_bits()))
        }
        (NumericParseIntRadix, [Value::Str(text), Value::Int(radix)]) => {
            let Some(r) = radix.to_u32().filter(|r| (2..=36).contains(r)) else {
                return Some(Err(defect(span, "static Int::parse invalid radix")));
            };
            let parsed = (|| {
                let (&first, rest) = text.as_bytes().split_first()?;
                let (neg, digits) = match first {
                    b'-' => (true, rest),
                    b'+' => (false, rest),
                    _ => (false, text.as_bytes()),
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
                    if d >= r {
                        return None;
                    }
                }
                let big = BigInt::parse_bytes(digits, r)?;
                Some(Value::Int(if neg { -big } else { big }))
            })();
            Ok(option(parsed))
        }
        (NumericFormatIntRadix, [Value::Int(value), Value::Int(radix)]) => {
            let Some(r) = radix.to_u32().filter(|r| (2..=36).contains(r)) else {
                return Some(Err(defect(span, "static Int::format invalid radix")));
            };
            Ok(Value::Str(value.to_str_radix(r)))
        }
        (MathFloor, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).floor().to_bits())),
        (MathCeil, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).ceil().to_bits())),
        (MathRound, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).round().to_bits())),
        (MathTrunc, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).trunc().to_bits())),
        (MathSqrt, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).sqrt().to_bits())),
        (MathPow, [Value::F64(a), Value::F64(b)]) => Ok(Value::F64(
            f64::from_bits(*a).powf(f64::from_bits(*b)).to_bits(),
        )),
        (MathExp, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).exp().to_bits())),
        (MathLn, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).ln().to_bits())),
        (MathSin, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).sin().to_bits())),
        (MathCos, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).cos().to_bits())),
        (MathTan, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).tan().to_bits())),
        (MathAtan2, [Value::F64(y), Value::F64(x)]) => Ok(Value::F64(
            f64::from_bits(*y).atan2(f64::from_bits(*x)).to_bits(),
        )),
        (MathAsin, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).asin().to_bits())),
        (MathAcos, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).acos().to_bits())),
        (MathAtan, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).atan().to_bits())),
        (MathLog2, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).log2().to_bits())),
        (MathLog10, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).log10().to_bits())),
        (MathHypot, [Value::F64(a), Value::F64(b)]) => Ok(Value::F64(
            f64::from_bits(*a).hypot(f64::from_bits(*b)).to_bits(),
        )),
        (MathSinh, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).sinh().to_bits())),
        (MathCosh, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).cosh().to_bits())),
        (MathTanh, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).tanh().to_bits())),
        (MathFma, [Value::F64(a), Value::F64(b), Value::F64(c)]) => Ok(Value::F64(
            f64::from_bits(*a)
                .mul_add(f64::from_bits(*b), f64::from_bits(*c))
                .to_bits(),
        )),
        (MathFloor, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).floor().to_bits())),
        (MathCeil, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).ceil().to_bits())),
        (MathRound, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).round().to_bits())),
        (MathTrunc, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).trunc().to_bits())),
        (MathSqrt, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).sqrt().to_bits())),
        (MathPow, [Value::F32(a), Value::F32(b)]) => Ok(Value::F32(
            f32::from_bits(*a).powf(f32::from_bits(*b)).to_bits(),
        )),
        (MathExp, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).exp().to_bits())),
        (MathLn, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).ln().to_bits())),
        (MathSin, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).sin().to_bits())),
        (MathCos, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).cos().to_bits())),
        (MathTan, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).tan().to_bits())),
        (MathAtan2, [Value::F32(y), Value::F32(x)]) => Ok(Value::F32(
            f32::from_bits(*y).atan2(f32::from_bits(*x)).to_bits(),
        )),
        (MathAsin, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).asin().to_bits())),
        (MathAcos, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).acos().to_bits())),
        (MathAtan, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).atan().to_bits())),
        (MathLog2, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).log2().to_bits())),
        (MathLog10, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).log10().to_bits())),
        (MathHypot, [Value::F32(a), Value::F32(b)]) => Ok(Value::F32(
            f32::from_bits(*a).hypot(f32::from_bits(*b)).to_bits(),
        )),
        (MathSinh, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).sinh().to_bits())),
        (MathCosh, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).cosh().to_bits())),
        (MathTanh, [Value::F32(bits)]) => Ok(Value::F32(f32::from_bits(*bits).tanh().to_bits())),
        (MathFma, [Value::F32(a), Value::F32(b), Value::F32(c)]) => Ok(Value::F32(
            f32::from_bits(*a)
                .mul_add(f32::from_bits(*b), f32::from_bits(*c))
                .to_bits(),
        )),
        (SysClzU32, [Value::Int(x)]) => {
            let Some(v) = x.to_u32() else {
                return Some(Err(defect(span, "Bits::leading_zeros_u32 requires U32")));
            };
            Ok(Value::Int(BigInt::from(v.leading_zeros())))
        }
        (SysCtzU32, [Value::Int(x)]) => {
            let Some(v) = x.to_u32() else {
                return Some(Err(defect(span, "Bits::trailing_zeros_u32 requires U32")));
            };
            Ok(Value::Int(BigInt::from(v.trailing_zeros())))
        }
        (SysPopcountU32, [Value::Int(x)]) => {
            let Some(v) = x.to_u32() else {
                return Some(Err(defect(span, "Bits::count_ones_u32 requires U32")));
            };
            Ok(Value::Int(BigInt::from(v.count_ones())))
        }
        (SysClzU64, [Value::Int(x)]) => {
            let Some(v) = x.to_u64() else {
                return Some(Err(defect(span, "Bits::leading_zeros_u64 requires U64")));
            };
            Ok(Value::Int(BigInt::from(v.leading_zeros())))
        }
        (SysCtzU64, [Value::Int(x)]) => {
            let Some(v) = x.to_u64() else {
                return Some(Err(defect(span, "Bits::trailing_zeros_u64 requires U64")));
            };
            Ok(Value::Int(BigInt::from(v.trailing_zeros())))
        }
        (SysPopcountU64, [Value::Int(x)]) => {
            let Some(v) = x.to_u64() else {
                return Some(Err(defect(span, "Bits::count_ones_u64 requires U64")));
            };
            Ok(Value::Int(BigInt::from(v.count_ones())))
        }
        (SysWrappingAddU64, [Value::Int(a), Value::Int(b)]) => {
            let (Some(a), Some(b)) = (a.to_u64(), b.to_u64()) else {
                return Some(Err(defect(span, "Bits::wrapping_add_u64 requires U64")));
            };
            Ok(Value::Int(BigInt::from(a.wrapping_add(b))))
        }
        (SysWrappingSubU64, [Value::Int(a), Value::Int(b)]) => {
            let (Some(a), Some(b)) = (a.to_u64(), b.to_u64()) else {
                return Some(Err(defect(span, "Bits::wrapping_sub_u64 requires U64")));
            };
            Ok(Value::Int(BigInt::from(a.wrapping_sub(b))))
        }
        (SysWrappingMulU64, [Value::Int(a), Value::Int(b)]) => {
            let (Some(a), Some(b)) = (a.to_u64(), b.to_u64()) else {
                return Some(Err(defect(span, "Bits::wrapping_mul_u64 requires U64")));
            };
            Ok(Value::Int(BigInt::from(a.wrapping_mul(b))))
        }
        (SysSaturatingAddU64, [Value::Int(a), Value::Int(b)]) => {
            let (Some(a), Some(b)) = (a.to_u64(), b.to_u64()) else {
                return Some(Err(defect(span, "Bits::saturating_add_u64 requires U64")));
            };
            Ok(Value::Int(BigInt::from(a.saturating_add(b))))
        }
        (SysSaturatingSubU64, [Value::Int(a), Value::Int(b)]) => {
            let (Some(a), Some(b)) = (a.to_u64(), b.to_u64()) else {
                return Some(Err(defect(span, "Bits::saturating_sub_u64 requires U64")));
            };
            Ok(Value::Int(BigInt::from(a.saturating_sub(b))))
        }
        (SysRotlU64, [Value::Int(x), Value::Int(n)]) => {
            let (Some(x), Some(n)) = (x.to_u64(), n.to_u32()) else {
                return Some(Err(defect(
                    span,
                    "Bits::rotate_left_u64 requires (U64, 0..64)",
                )));
            };
            Ok(Value::Int(BigInt::from(x.rotate_left(n))))
        }
        (SysRotrU64, [Value::Int(x), Value::Int(n)]) => {
            let (Some(x), Some(n)) = (x.to_u64(), n.to_u32()) else {
                return Some(Err(defect(
                    span,
                    "Bits::rotate_right_u64 requires (U64, 0..64)",
                )));
            };
            Ok(Value::Int(BigInt::from(x.rotate_right(n))))
        }
        (SysBswapU64, [Value::Int(x)]) => {
            let Some(v) = x.to_u64() else {
                return Some(Err(defect(span, "Bits::swap_bytes_u64 requires U64")));
            };
            Ok(Value::Int(BigInt::from(v.swap_bytes())))
        }
        (SysReverseBitsU64, [Value::Int(x)]) => {
            let Some(v) = x.to_u64() else {
                return Some(Err(defect(span, "Bits::reverse_bits_u64 requires U64")));
            };
            Ok(Value::Int(BigInt::from(v.reverse_bits())))
        }
        (
            StringAt
            | BytesFromArray
            | BytesFromU8
            | BytesFromSlice
            | StringEncodeUtf8
            | StringDecodeUtf8
            | StringStartsWith
            | StringEndsWith
            | StringContains
            | StringIndexOfRaw
            | StringLastIndexOfRaw
            | StringTrim
            | StringTrimStart
            | StringTrimEnd
            | StringSplit
            | StringReplace
            | StringJoin
            | StringRepeat
            | StringToAsciiLower
            | StringToAsciiUpper
            | StringScalars
            | StringFromScalars
            | BytesConcatAll
            | BytesToHex
            | BytesFromHex
            | FloatParseF64Raw
            | FloatParseF32Raw
            | NumericF32ToF64
            | NumericF64ToF32
            | NumericF32ToBits
            | NumericF32FromBits
            | NumericF64ToBits
            | NumericF64FromBits
            | NumericParseIntRadix
            | NumericFormatIntRadix
            | MathFloor
            | MathCeil
            | MathRound
            | MathTrunc
            | MathSqrt
            | MathPow
            | MathExp
            | MathLn
            | MathSin
            | MathCos
            | MathTan
            | MathAtan2
            | MathAsin
            | MathAcos
            | MathAtan
            | MathLog2
            | MathLog10
            | MathHypot
            | MathSinh
            | MathCosh
            | MathTanh
            | MathFma
            | SysClzU32
            | SysCtzU32
            | SysPopcountU32
            | SysClzU64
            | SysCtzU64
            | SysPopcountU64
            | SysWrappingAddU64
            | SysWrappingSubU64
            | SysWrappingMulU64
            | SysSaturatingAddU64
            | SysSaturatingSubU64
            | SysRotlU64
            | SysRotrU64
            | SysBswapU64
            | SysReverseBitsU64,
            _,
        ) => Err(nonstatic(span)),
        _ => return None,
    })
}

impl Checker<'_> {
    pub(crate) fn eval_primitive(
        &mut self,
        env: &Env,
        intrinsic: Intrinsic,
        mut args: Vec<Value>,
        span: Span,
    ) -> Eval {
        use Intrinsic::*;
        match (intrinsic, args.as_slice()) {
            (PlatformTargetOs, []) => Ok(Value::Str(
                self.hir
                    .target
                    .platform_os_for(self.hir.target_triple.as_deref())
                    .to_owned(),
            )),
            (PlatformTargetArch, []) => Ok(Value::Str(
                self.hir
                    .target
                    .platform_arch_for(self.hir.target_triple.as_deref())
                    .to_owned(),
            )),
            (PlatformTargetName, []) => Ok(Value::Str(self.hir.target.as_str().to_owned())),
            (PlatformTargetIsLittleEndian, []) => {
                Ok(Value::Bool(self.hir.target.platform_is_little_endian_for(
                    self.hir.target_triple.as_deref(),
                )))
            }
            (PlatformTargetPointerWidth, []) => Ok(Value::Int(BigInt::from(
                self.hir
                    .target
                    .platform_pointer_width_for(self.hir.target_triple.as_deref()),
            ))),
            (
                PlatformTargetOs
                | PlatformTargetArch
                | PlatformTargetName
                | PlatformTargetIsLittleEndian
                | PlatformTargetPointerWidth,
                _,
            ) => Err(nonstatic(span)),
            (CompileError, [Value::Str(message)]) => Err(Signal::CompileError {
                code: Code::E0832,
                span,
                message: message.clone(),
            }),
            (MetaAssert, [Value::Bool(true), ..]) => Ok(Value::Unit),
            (MetaAssert, [Value::Bool(false), Value::Str(message)]) => Err(Signal::CompileError {
                code: Code::E0830,
                span,
                message: message.clone(),
            }),
            (MetaAssert, [Value::Bool(false)]) => Err(Signal::CompileError {
                code: Code::E0830,
                span,
                message: "static assertion failed".into(),
            }),
            (Panic, _) => Err(defect(span, "static evaluation panicked")),
            (Pre, [_]) => Ok(args.pop().unwrap_or(Value::Unit)),
            (IsTag, [Value::Tag(actual, _), Value::Str(expected)]) => {
                Ok(Value::Bool(actual == expected))
            }
            (Len | ProofLen, [Value::Array(items)]) => Ok(integer(items.len())),
            (Len | ProofLen, [Value::Map(items)]) => Ok(integer(items.len())),
            (Len | ProofLen, [Value::Str(str)]) => Ok(integer(str.chars().count())),
            (Len | ProofLen, [Value::Bytes(bytes)]) => Ok(integer(bytes.len())),
            (
                Clone,
                [
                    Value::Array(_)
                    | Value::Tuple(_)
                    | Value::Record(_)
                    | Value::Map(_)
                    | Value::Tag(_, _),
                ],
            ) => Ok(args.pop().unwrap_or(Value::Unit)),
            (Clone, [_]) => Err(Signal::Error(
                Code::E0530,
                span,
                "clone requires a clonable shared object",
            )),
            (TypeName, [Value::Type(ty)]) => Ok(Value::Str(ty.display(self.hir).to_string())),
            (Fields, [Value::Type(ty)]) => self.eval_fields(env, ty, span),
            (ReflectTupleLen, [Value::Type(ty)]) => self.eval_tuple_len(env, ty, span),
            (ReflectTypeKind, [Value::Type(ty)]) => {
                let target = self.normalize(ty).erased_base();
                let tag = match &target {
                    Ty::Param(_)
                    | Ty::Infer(_)
                    | Ty::Projection(..)
                    | Ty::Computed(_)
                    | Ty::Unknown => {
                        return Err(Signal::Dependent(span));
                    }
                    Ty::Bool
                    | Ty::Int
                    | Ty::F32
                    | Ty::F64
                    | Ty::Str
                    | Ty::Bytes
                    | Ty::Literal(_) => "Primitive",
                    Ty::Unit => "Unit",
                    Ty::Never => "Never",
                    Ty::Record(..) => "Record",
                    Ty::Tuple(_) => "Tuple",
                    Ty::Array(_) => "Array",
                    Ty::Map(..) => "Map",
                    Ty::Set(_) => "Set",
                    Ty::Callable(_) => "Fn",
                    Ty::Adt(adt) => match adt.kind {
                        AdtKind::Nominal => "Nominal",
                        AdtKind::Sum => "Sum",
                    },
                    Ty::TypeValue(_)
                    | Ty::SumSpec(_)
                    | Ty::Entity(_)
                    | Ty::TypeFn { .. }
                    | Ty::Domain(_)
                    | Ty::Fragment(..)
                    | Ty::Refined(..) => "Meta",
                };
                Ok(Value::Tag(tag.into(), Vec::new()))
            }
            (ReflectIsWritable, [Value::Type(ty)]) => {
                let target = self.normalize(ty);
                match self.is_writable_ty(env, &target) {
                    Some(v) => Ok(Value::Bool(v)),
                    None => Err(Signal::Dependent(span)),
                }
            }
            (ReflectIsComposite, [Value::Type(ty)]) => {
                let target = self.normalize(ty);
                match self.is_composite_ty(env, &target) {
                    Some(v) => Ok(Value::Bool(v)),
                    None => Err(Signal::Dependent(span)),
                }
            }
            (ReflectIsLinear, [Value::Type(ty)]) => {
                let target = self.normalize(ty);
                match &target {
                    Ty::Param(_)
                    | Ty::Infer(_)
                    | Ty::Projection(..)
                    | Ty::Computed(_)
                    | Ty::Unknown => Err(Signal::Dependent(span)),
                    _ => Ok(Value::Bool(self.is_must_consume_ty(env, &target))),
                }
            }
            (ReflectIsFlat, [Value::Type(ty)]) => {
                let target = self.normalize(ty);
                match self.flat_layout_info_ty(env, &target) {
                    Some(opt) => Ok(Value::Bool(opt.is_some())),
                    None => Err(Signal::Dependent(span)),
                }
            }
            (MetaIsPortable, [Value::Type(ty)]) => {
                let target = self.normalize(ty);
                let mut active = Vec::new();
                match self.is_thread_local_ty(env, &target, &mut active) {
                    Some(v) => Ok(Value::Bool(!v)),
                    None => Err(Signal::Dependent(span)),
                }
            }
            (ReflectSizeOf, [Value::Type(ty)]) => {
                let target = self.normalize(ty);
                match self.flat_layout_info_ty(env, &target) {
                    Some(Some((size, _))) => Ok(Value::Int(BigInt::from(size))),
                    Some(None) => Err(Signal::Error(
                        Code::E0818,
                        span,
                        "Meta::size_of requires a flat zero-GC type",
                    )),
                    None => Err(Signal::Dependent(span)),
                }
            }
            (ReflectAlignOf, [Value::Type(ty)]) => {
                let target = self.normalize(ty);
                match self.flat_layout_info_ty(env, &target) {
                    Some(Some((_, align))) => Ok(Value::Int(BigInt::from(align))),
                    Some(None) => Err(Signal::Error(
                        Code::E0818,
                        span,
                        "Meta::align_of requires a flat zero-GC type",
                    )),
                    None => Err(Signal::Dependent(span)),
                }
            }
            (ReflectOffsetOf, [Value::Type(ty), Value::Str(key)]) => {
                let target = self.normalize(ty);
                match self.field_offset_of_ty(env, &target, key, span) {
                    Ok(Some(Some(off))) => Ok(Value::Int(BigInt::from(off))),
                    Ok(Some(None)) => Err(Signal::Error(
                        Code::E0818,
                        span,
                        "Meta::offset_of requires a flat zero-GC record type",
                    )),
                    Ok(None) => Err(Signal::Dependent(span)),
                    Err((code, sp, msg)) => Err(Signal::Error(code, sp, msg)),
                }
            }
            (SumCases, [Value::Type(ty)]) => match self.normalize(ty) {
                Ty::Param(_)
                | Ty::Infer(_)
                | Ty::Projection(..)
                | Ty::Computed(_)
                | Ty::Unknown => Err(Signal::Dependent(span)),
                Ty::Adt(adt) => {
                    if adt.kind != AdtKind::Sum {
                        return Err(Signal::Error(
                            Code::E0818,
                            span,
                            "sum_cases requires a sum type",
                        ));
                    }
                    if !self.is_fully_accessible_in(&adt, env.effective_scope()) {
                        return Err(Signal::Error(
                            Code::E0308,
                            span,
                            "type representation is sealed",
                        ));
                    }
                    if self.adts.gadt_sums.contains(&adt.definition)
                        && adt.arguments.iter().any(|arg| {
                            matches!(arg, crate::GenericValue::Type(t) if t.has_unresolved_static_type())
                        })
                    {
                        return Err(Signal::Dependent(span));
                    }
                    Ok(Value::Array(
                        self.sum_variants(&adt)
                            .into_iter()
                            .map(|(tag, payload)| {
                                Value::Record(std::collections::BTreeMap::from([
                                    ("arity".into(), Value::Int(BigInt::from(payload.len()))),
                                    ("tag".into(), Value::Str(tag)),
                                ]))
                            })
                            .collect(),
                    ))
                }
                _ => Err(Signal::Error(
                    Code::E0818,
                    span,
                    "sum_cases requires a sum type",
                )),
            },
            (NumericToFloat, [Value::Int(value)]) => {
                let is_f32 = self.types.get(&span).is_some_and(|t| {
                    let concrete = crate::subst::substitute(t, &env.generics.values);
                    self.normalize(&concrete).erased_base() == Ty::F32
                });
                if is_f32 {
                    Ok(Value::F32(
                        value
                            .to_f32()
                            .unwrap_or_else(|| {
                                if value.is_negative() {
                                    f32::NEG_INFINITY
                                } else {
                                    f32::INFINITY
                                }
                            })
                            .to_bits(),
                    ))
                } else {
                    Ok(Value::F64(
                        value
                            .to_f64()
                            .unwrap_or_else(|| {
                                if value.is_negative() {
                                    f64::NEG_INFINITY
                                } else {
                                    f64::INFINITY
                                }
                            })
                            .to_bits(),
                    ))
                }
            }
            (NumericTrunc, [Value::F64(value)]) => {
                let value = f64::from_bits(*value);
                let integer = BigInt::from_f64(value.trunc());
                Ok(integer.map_or_else(
                    || Value::Tag("None".into(), Vec::new()),
                    |value| Value::Tag("Some".into(), vec![Value::Int(value)]),
                ))
            }
            (NumericTrunc, [Value::F32(value)]) => {
                let value = f64::from(f32::from_bits(*value));
                let integer = BigInt::from_f64(value.trunc());
                Ok(integer.map_or_else(
                    || Value::Tag("None".into(), Vec::new()),
                    |value| Value::Tag("Some".into(), vec![Value::Int(value)]),
                ))
            }
            _ => Err(nonstatic(span)),
        }
    }

    pub(super) fn eval_reflect(
        &mut self,
        env: &mut Env,
        intrinsic: Intrinsic,
        args: &[Value],
        span: Span,
    ) -> Eval {
        use crate::value::QuotedEntity;
        use lang_hir::DefinitionKind;

        let collect_attrs =
            |checker: &mut Self, local: &Env, exprs: Vec<ExprId>, attr_ty: &Ty| -> Value {
                let expected = checker.normalize(attr_ty);
                let mut out = Vec::new();
                for e in exprs {
                    if let Some((t, v)) = checker.metadata(local, e)
                        && checker.normalize(&t) == expected
                    {
                        out.push(v);
                    }
                }
                Value::Array(out.into())
            };

        match (intrinsic, args) {
            (Intrinsic::ReflectAttrs, [Value::Type(target), Value::Type(attr_ty)]) => {
                let norm = self.normalize(target);
                let Ty::Adt(adt) = norm else {
                    return Err(Signal::Error(
                        Code::E0818,
                        span,
                        "Meta::attrs requires a declared type, member, function, effect, effect operation, or sub target",
                    ));
                };
                let def = self.hir.definition(adt.definition);
                let Some(stmt) = def.stmt else {
                    return Ok(Value::Array(Vec::new().into()));
                };
                let local = self.instantiate_adt(&adt);
                let exprs = self.ast(local.ctx.file).stmt(stmt).value.attrs.clone();
                Ok(collect_attrs(self, &local, exprs, attr_ty))
            }
            (Intrinsic::ReflectAttrs, [Value::Entity(entity), Value::Type(attr_ty)]) => {
                match entity {
                    QuotedEntity::Def(def_id) => {
                        let def = self.hir.definition(*def_id);
                        let Some(stmt) = def.stmt else {
                            return Ok(Value::Array(Vec::new().into()));
                        };
                        let file = def.name.span.file;
                        if file == lang_source::span::FileId::BUILTIN {
                            return Ok(Value::Array(Vec::new().into()));
                        }
                        let local = Env::new(file, def.scope);
                        let exprs = self.ast(file).stmt(stmt).value.attrs.clone();
                        Ok(collect_attrs(self, &local, exprs, attr_ty))
                    }
                    QuotedEntity::Module(_) => Ok(Value::Array(Vec::new().into())),
                    QuotedEntity::Field(adt, key) => {
                        let def = self.hir.definition(adt.definition);
                        let Some(stmt) = def.stmt else {
                            return Err(Signal::Error(
                                Code::E0818,
                                span,
                                "invalid metadata coordinate",
                            ));
                        };
                        if !self.is_fully_accessible_in(adt, env.effective_scope()) {
                            return Err(Signal::Error(
                                Code::E0308,
                                span,
                                "type representation is sealed",
                            ));
                        }
                        let local = self.instantiate_adt(adt);
                        let exprs = match &self.ast(local.ctx.file).stmt(stmt).value.kind {
                            StmtKind::Type(declaration) => match &declaration.definition {
                                TypeDefinition::Data(rep) => {
                                    let ast = self.ast(local.ctx.file);
                                    let peeled = lang_hir::Program::peel_refined_ty(ast, *rep);
                                    if let Type::Record { fields, .. } = &ast.ty(peeled).value {
                                        if let Some(field) =
                                            fields.iter().find(|field| field.name.value == *key)
                                        {
                                            field.attrs.clone()
                                        } else {
                                            return Err(Signal::Error(
                                                Code::E0818,
                                                span,
                                                "invalid metadata coordinate",
                                            ));
                                        }
                                    } else {
                                        return Err(Signal::Error(
                                            Code::E0818,
                                            span,
                                            "Meta::attrs field target requires a nominal record type",
                                        ));
                                    }
                                }
                                _ => {
                                    return Err(Signal::Error(
                                        Code::E0818,
                                        span,
                                        "Meta::attrs field target requires a nominal record type",
                                    ));
                                }
                            },
                            _ => {
                                return Err(Signal::Error(
                                    Code::E0818,
                                    span,
                                    "Meta::attrs field target requires a nominal record type",
                                ));
                            }
                        };
                        Ok(collect_attrs(self, &local, exprs, attr_ty))
                    }
                    QuotedEntity::Variant(adt, tag) => {
                        if !self.is_fully_accessible_in(adt, env.effective_scope()) {
                            return Err(Signal::Error(
                                Code::E0308,
                                span,
                                "type representation is sealed",
                            ));
                        }
                        let Some((attr_env, exprs)) =
                            self.variant_metadata(adt, tag, &mut Default::default())
                        else {
                            return Err(Signal::Error(
                                Code::E0818,
                                span,
                                "invalid metadata coordinate",
                            ));
                        };
                        Ok(collect_attrs(self, &attr_env, exprs, attr_ty))
                    }
                }
            }
            (Intrinsic::ReflectAttrs, _) => Err(Signal::Error(
                Code::E0818,
                span,
                "Meta::attrs requires a quoted declaration or member target and attribute type <A>",
            )),
            (Intrinsic::ReflectOps, [Value::Entity(QuotedEntity::Def(eff_id))]) => {
                let leaves = self.eval_effect_leaves_by_id(env.effective_scope(), *eff_id, span)?;
                let mut names: Vec<String> = leaves
                    .into_iter()
                    .flat_map(|id| {
                        self.hir
                            .effect_operations(id)
                            .map(|op_id| self.hir.definition(op_id).name.value.clone())
                            .collect::<Vec<_>>()
                    })
                    .collect();
                names.sort();
                names.dedup();
                Ok(Value::Array(names.into_iter().map(Value::Str).collect()))
            }
            (Intrinsic::ReflectOps, _) => Err(Signal::Error(
                Code::E0818,
                span,
                "Meta::ops requires a quoted effect '<@Eff>' target",
            )),
            (Intrinsic::ReflectFns, [Value::Entity(entity)]) => {
                let scope = match entity {
                    QuotedEntity::Module(s) => Some(*s),
                    QuotedEntity::Def(id) => match self.hir.definition(*id).kind {
                        DefinitionKind::Namespace(s) => Some(s),
                        _ => None,
                    },
                    QuotedEntity::Field(..) | QuotedEntity::Variant(..) => None,
                };
                let Some(scope) = scope else {
                    return Err(Signal::Error(
                        Code::E0818,
                        span,
                        "Meta::fns requires a quoted sub or module target",
                    ));
                };
                let mut names: Vec<String> = self
                    .hir
                    .scope_entries(scope)
                    .into_iter()
                    .filter_map(|(name, res, vis)| {
                        let def_id = res.definition()?;
                        if self.hir.definition(def_id).kind == DefinitionKind::Function
                            && self.hir.is_visible(scope, env.effective_scope(), vis)
                        {
                            Some(name)
                        } else {
                            None
                        }
                    })
                    .collect();
                names.sort();
                Ok(Value::Array(names.into_iter().map(Value::Str).collect()))
            }
            (Intrinsic::ReflectFns, _) => Err(Signal::Error(
                Code::E0818,
                span,
                "Meta::fns requires a quoted sub or module target",
            )),
            _ => Err(nonstatic(span)),
        }
    }

    pub(crate) fn eval_embed_resource(
        &mut self,
        is_str: bool,
        raw_path: &str,
        path_span: Span,
        callee_span: Span,
    ) -> Eval {
        let owner = self.hir.file(callee_span.file).token_source(callee_span);
        let file = self.hir.file(owner.file);
        let is_interface = file.kind == lang_syntax::parser::FileKind::Interface;
        let mount = file
            .path
            .iter()
            .next()
            .and_then(std::ffi::OsStr::to_str)
            .unwrap_or("pkg")
            .to_owned();
        let (normalized, raw_bytes) = self
            .hir
            .resource_context()
            .load_raw(is_interface, &mount, raw_path)
            .map_err(|(is_limit, message)| Signal::CompileError {
                code: if is_limit { Code::E0815 } else { Code::E0208 },
                span: path_span,
                message,
            })?;
        if !is_interface {
            self.staging
                .resource_dedup_sizes
                .insert((mount, normalized.clone()), raw_bytes.len());
            let total: usize = self.staging.resource_dedup_sizes.values().sum();
            if total > lang_hir::MAX_PACKAGE_RESOURCE_BYTES {
                return Err(Signal::CompileError {
                    code: Code::E0815,
                    span: path_span,
                    message: format!(
                        "package embedded resources exceed total limit of {} bytes",
                        lang_hir::MAX_PACKAGE_RESOURCE_BYTES
                    ),
                });
            }
        }
        if is_str {
            let text = std::str::from_utf8(&raw_bytes).map_err(|err| Signal::CompileError {
                code: Code::E0815,
                span: path_span,
                message: format!("resource '{normalized}' is not valid UTF-8: {err}"),
            })?;
            let normalized_text = text.replace("\r\n", "\n");
            let stored_bytes: std::sync::Arc<[u8]> =
                std::sync::Arc::from(normalized_text.as_bytes());
            self.staging
                .embedded_resources
                .insert(path_span, (normalized, stored_bytes));
            Ok(Value::Str(normalized_text))
        } else {
            let vec = raw_bytes.to_vec();
            self.staging
                .embedded_resources
                .insert(path_span, (normalized, raw_bytes));
            Ok(Value::Bytes(vec))
        }
    }

    pub(super) fn eval_field_entity(
        &mut self,
        env: &mut Env,
        slots: &mut super::Frame,
        base: lang_syntax::syntax::TypeId,
        field: &lang_syntax::syntax::Member,
        span: Span,
        fuel: &mut super::Budget,
    ) -> Eval {
        use crate::value::QuotedEntity;
        let mut quoted = env.clone();
        quoted.flags.allow_domain = true;
        quoted.generics_mut().values.extend(
            slots
                .locals
                .iter()
                .map(|(&k, value)| (k, crate::GenericValue::Data(value.clone()))),
        );
        let inner_base = match self.ast(env.ctx.file).ty(base).value {
            lang_syntax::syntax::Type::Raw(inner) => inner,
            _ => base,
        };
        let raw_base = self.type_expr(&mut quoted, inner_base);
        let base_ty = self.normalize(&raw_base);
        if matches!(
            base_ty,
            Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Computed(_) | Ty::Unknown
        ) {
            return Err(Signal::Dependent(span));
        }
        let Ty::Adt(adt) = base_ty else {
            return Err(Signal::Error(
                Code::E0818,
                span,
                "Meta::attrs field target requires a nominal record type",
            ));
        };
        let key = match field {
            lang_syntax::syntax::Member::Name(name) => name.value.clone(),
            lang_syntax::syntax::Member::Computed(expr) => {
                let Value::Str(s) = self.evaluate(env, slots, *expr, fuel)? else {
                    return Err(Signal::Error(
                        Code::E0818,
                        span,
                        "invalid metadata coordinate",
                    ));
                };
                s
            }
            lang_syntax::syntax::Member::Index(_) => {
                return Err(Signal::Error(
                    Code::E0818,
                    span,
                    "Meta::attrs field target requires a nominal record type",
                ));
            }
        };
        Ok(Value::Entity(QuotedEntity::Field(adt, key)))
    }

    pub(super) fn variant_metadata(
        &mut self,
        adt: &Adt,
        tag: &str,
        visited: &mut std::collections::HashSet<DefinitionId>,
    ) -> Option<(Env, Vec<ExprId>)> {
        if !visited.insert(adt.definition) {
            return None;
        }
        let mut local = self.instantiate_adt(adt);
        let definition = self.hir.definition(adt.definition);
        let StmtKind::Type(declaration) =
            &self.ast(local.ctx.file).stmt(definition.stmt?).value.kind
        else {
            return None;
        };
        let TypeDefinition::Sum(variants) = &declaration.definition else {
            return None;
        };
        for variant in variants {
            match variant {
                Variant::Constructor { name, attrs, .. } if name.value == tag => {
                    return Some((local, attrs.clone()));
                }
                Variant::Spread(ty) => {
                    if let Ty::Adt(subset) = self.type_expr(&mut local, *ty)
                        && let Some(found) = self.variant_metadata(&subset, tag, visited)
                    {
                        return Some(found);
                    }
                }
                _ => {}
            }
        }
        None
    }

    fn unwrap_accessible_target(&mut self, env: &Env, ty: &Ty, span: Span) -> Eval<(Ty, Ty)> {
        let original = self.normalize(ty);
        let mut cur = original.clone();
        while let Ty::Adt(adt) = &cur {
            if !self.is_fully_accessible_in(adt, env.effective_scope()) {
                return Err(Signal::Error(
                    Code::E0308,
                    span,
                    "type representation is sealed",
                ));
            }
            if adt.kind != AdtKind::Nominal {
                break;
            }
            if self.hir.unit_constructor(adt.definition) {
                cur = Ty::Unit;
                break;
            }
            let Some(rep) = self.representation(env, adt) else {
                break;
            };
            cur = self.normalize(&rep);
        }
        Ok((original, cur))
    }

    fn eval_fields(&mut self, env: &Env, ty: &Ty, span: Span) -> Eval {
        let field_record = |key: Value, mode: crate::MemberMode, has_default: bool| {
            let slot = Value::Tag(if mode.variable { "Var" } else { "Let" }.into(), Vec::new());
            let access = Value::Tag(
                match mode.mode {
                    syntax::Mode::Ref => "Ref",
                    syntax::Mode::Mut => "Mut",
                    syntax::Mode::Shared => "SharedMut",
                    _ => "Immutable",
                }
                .into(),
                Vec::new(),
            );
            let mut map = std::collections::BTreeMap::new();
            map.insert("key".into(), key);
            map.insert("slot".into(), slot);
            map.insert("access".into(), access);
            map.insert("has_default".into(), Value::Bool(has_default));
            Value::Record(map)
        };
        let (original, cur) = self.unwrap_accessible_target(env, ty, span)?;
        let defaults = self.record_defaults(&Some(original));
        match &cur {
            Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Computed(_) | Ty::Unknown => {
                Err(Signal::Dependent(span))
            }
            Ty::Record(fields, _) => Ok(Value::Array(
                fields
                    .iter()
                    .map(|(key, member)| {
                        field_record(Value::Str(key.clone()), member.mode, defaults.contains(key))
                    })
                    .collect(),
            )),
            _ => Err(Signal::Error(
                Code::E0818,
                span,
                "fields requires an accessible record type",
            )),
        }
    }

    fn eval_tuple_len(&mut self, env: &Env, ty: &Ty, span: Span) -> Eval {
        let (_, cur) = self.unwrap_accessible_target(env, ty, span)?;
        match &cur {
            Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Computed(_) | Ty::Unknown => {
                Err(Signal::Dependent(span))
            }
            Ty::Tuple(items) => Ok(integer(items.len())),
            Ty::Unit => Ok(integer(0)),
            _ => Err(Signal::Error(
                Code::E0818,
                span,
                "tuple_len requires an accessible tuple type",
            )),
        }
    }

    pub(super) fn eval_default_value(
        &mut self,
        env: &mut Env,
        args: &[Value],
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        fn contains_non_meta(value: &Value) -> bool {
            match value {
                Value::Closure { .. } | Value::Type(_) => true,
                Value::Array(items) => items.iter().any(|item| contains_non_meta(&item)),
                Value::Tuple(items) | Value::Tag(_, items) => items.iter().any(contains_non_meta),
                Value::Record(fields) => fields.values().any(contains_non_meta),
                Value::Map(entries) => entries
                    .iter()
                    .any(|(k, v)| contains_non_meta(k) || contains_non_meta(v)),
                _ => false,
            }
        }
        let [Value::Type(target), Value::Str(key)] = args else {
            return Err(nonstatic(span));
        };
        let norm = self.normalize(target);
        let Ty::Adt(adt) = &norm else {
            return Err(Signal::Error(
                Code::E0818,
                span,
                "default_value requires an accessible nominal record type",
            ));
        };
        if !self.is_fully_accessible_in(adt, env.effective_scope()) {
            return Err(Signal::Error(
                Code::E0308,
                span,
                "type representation is sealed",
            ));
        }
        let def = self.hir.definition(adt.definition);
        let Some(stmt) = def.stmt else {
            return Ok(none());
        };
        let mut local = self.instantiate_adt(adt);
        local.ctx.phase = Phase::MetaValue;
        let default_expr = match &self.ast(local.ctx.file).stmt(stmt).value.kind {
            StmtKind::Type(declaration) => match &declaration.definition {
                TypeDefinition::Data(rep) => {
                    let ast = self.ast(local.ctx.file);
                    let peeled = lang_hir::Program::peel_refined_ty(ast, *rep);
                    if let Type::Record { fields, .. } = &ast.ty(peeled).value {
                        let Some(field) = fields.iter().find(|f| f.name.value == *key) else {
                            return Err(Signal::Error(
                                Code::E0336,
                                span,
                                "unknown record field key",
                            ));
                        };
                        field.default
                    } else {
                        return Err(Signal::Error(
                            Code::E0818,
                            span,
                            "default_value requires an accessible nominal record type",
                        ));
                    }
                }
                _ => {
                    return Err(Signal::Error(
                        Code::E0818,
                        span,
                        "default_value requires an accessible nominal record type",
                    ));
                }
            },
            _ => return Ok(none()),
        };
        let Some(default_expr) = default_expr else {
            return Ok(none());
        };
        let val = self.evaluate(&mut local, &mut Frame::default(), default_expr, fuel)?;
        if contains_non_meta(&val) {
            return Err(Signal::Error(
                Code::E0816,
                span,
                "default value cannot be exported from static evaluation",
            ));
        }
        Ok(Value::Tag("Some".into(), vec![val]))
    }
}
