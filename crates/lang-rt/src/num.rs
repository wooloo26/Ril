use std::{borrow::Cow, cmp::Ordering};

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};

use crate::{GcRuntime, ObjRef, Value, gc::BoxedObj};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(transparent)]
pub struct RtInt(pub u64);

impl From<RtInt> for Value {
    fn from(value: RtInt) -> Self {
        Self(value.0)
    }
}

impl Value {
    pub const SMALL_INT_TAG: u64 = 1;

    pub const fn from_small_int(number: i64) -> Option<Self> {
        // 63-bit signed integer stored in bits [63:1] with low tag bit 1.
        if number >= (i64::MIN >> 1) && number <= (i64::MAX >> 1) {
            Some(Self(
                (u64::from_ne_bytes(number.to_ne_bytes()) << 1) | Self::SMALL_INT_TAG,
            ))
        } else {
            None
        }
    }

    pub const fn small_int(self) -> Option<i64> {
        if self.0 & Self::SMALL_INT_TAG != 0 {
            Some(i64::from_ne_bytes(self.0.to_ne_bytes()) >> 1)
        } else {
            None
        }
    }

    pub const fn is_immediate(self) -> bool {
        self.0 == 0 || (self.0 & 0b111) != 0
    }
}

pub(crate) enum Integer<'a> {
    Small(i64),
    Large(&'a BigInt),
}

impl<'a> Integer<'a> {
    fn from_value(value: Value, object: Option<ObjRef<'a>>) -> Option<Self> {
        if let Some(number) = value.small_int() {
            return Some(Self::Small(number));
        }
        match object {
            Some(ObjRef::Int(number)) => Some(Self::Large(number)),
            _ => None,
        }
    }

    fn into_big(self) -> Cow<'a, BigInt> {
        match self {
            Self::Small(number) => Cow::Owned(number.into()),
            Self::Large(number) => Cow::Borrowed(number),
        }
    }

    pub(crate) fn is_negative(&self) -> bool {
        match self {
            Self::Small(number) => *number < 0,
            Self::Large(number) => number.is_negative(),
        }
    }

    pub(crate) fn compare(self, other: Self) -> Ordering {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => a.cmp(&b),
            (a, b) => a.into_big().cmp(&b.into_big()),
        }
    }
}

impl ToPrimitive for Integer<'_> {
    fn to_i64(&self) -> Option<i64> {
        match self {
            Self::Small(number) => Some(*number),
            Self::Large(number) => number.to_i64(),
        }
    }

    fn to_u64(&self) -> Option<u64> {
        match self {
            Self::Small(number) => number.to_u64(),
            Self::Large(number) => number.to_u64(),
        }
    }

    fn to_i128(&self) -> Option<i128> {
        match self {
            Self::Small(number) => Some(i128::from(*number)),
            Self::Large(number) => number.to_i128(),
        }
    }

    fn to_u128(&self) -> Option<u128> {
        match self {
            Self::Small(number) => u128::try_from(*number).ok(),
            Self::Large(number) => number.to_u128(),
        }
    }

    fn to_f64(&self) -> Option<f64> {
        match self {
            Self::Small(number) => number.to_f64(),
            Self::Large(number) => number.to_f64(),
        }
    }
}

impl GcRuntime {
    pub fn int(&mut self, int: BigInt) -> RtInt {
        if let Some(value) = int.to_i64().and_then(Value::from_small_int) {
            return RtInt(value.0);
        }
        RtInt(self.alloc_boxed(BoxedObj::Int(int)).0)
    }

    pub(crate) fn int_i64(&mut self, number: i64) -> Value {
        Value::from_small_int(number).unwrap_or_else(|| self.int(number.into()).into())
    }

    pub(crate) fn int_u64(&mut self, number: u64) -> Value {
        i64::try_from(number)
            .ok()
            .and_then(Value::from_small_int)
            .unwrap_or_else(|| self.int(number.into()).into())
    }

    pub(crate) fn integer(&self, value: Value) -> Option<Integer<'_>> {
        Integer::from_value(value, self.object(value))
    }

    pub(crate) fn binary(&mut self, op: &str, a: Value, b: Value) -> Result<Value, &'static str> {
        match op {
            "==" => return self.equal(a, b).map(Value::boolean),
            "!=" => return self.equal(a, b).map(|value| Value::boolean(!value)),
            _ => {}
        }
        let objects = (self.object(a), self.object(b));
        let integers = (
            Integer::from_value(a, objects.0.as_ref().and_then(|_| self.object(a))),
            Integer::from_value(b, objects.1.as_ref().and_then(|_| self.object(b))),
        );
        match op {
            "<" | "<=" | ">" | ">=" => {
                let order = if let (Some(a), Some(b)) = integers {
                    Some(a.compare(b))
                } else if let (Some(fa), Some(fb)) = (a.as_f32(), b.as_f32()) {
                    fa.partial_cmp(&fb)
                } else {
                    match objects {
                        (Some(ObjRef::F64(a)), Some(ObjRef::F64(b))) => {
                            f64::from_bits(a).partial_cmp(&f64::from_bits(b))
                        }
                        (Some(ObjRef::Str(a)), Some(ObjRef::Str(b))) => {
                            Some(a.as_str().cmp(b.as_str()))
                        }
                        (Some(ObjRef::Bytes(a)), Some(ObjRef::Bytes(b))) => Some(a.cmp(b)),
                        _ => return Err("invalid comparison operands"),
                    }
                };
                return Ok(Value::boolean(match op {
                    "<" => order == Some(Ordering::Less),
                    ">" => order == Some(Ordering::Greater),
                    "<=" => matches!(order, Some(Ordering::Less | Ordering::Equal)),
                    _ => matches!(order, Some(Ordering::Greater | Ordering::Equal)),
                }));
            }
            _ => {}
        }
        if let (Some(a), Some(b)) = integers {
            if let (Integer::Small(a), Integer::Small(b)) = (&a, &b)
                && let Some(number) = small_arithmetic(op, *a, *b)?
            {
                return Ok(self.int_i64(number));
            }
            let result = big_arithmetic(op, &a.into_big(), &b.into_big())?;
            return Ok(self.int(result).into());
        }
        if let (Some(fa), Some(fb)) = (a.as_f32(), b.as_f32()) {
            let res = match op {
                "+" => fa + fb,
                "-" => fa - fb,
                "*" => fa * fb,
                "/" => fa / fb,
                "%" => fa % fb,
                _ => return Err("invalid floating-point operator"),
            };
            return Ok(Value::from_f32(res));
        }
        let bits = match objects {
            (Some(ObjRef::F64(a)), Some(ObjRef::F64(b))) => {
                let (a, b) = (f64::from_bits(a), f64::from_bits(b));
                match op {
                    "+" => (a + b).to_bits(),
                    "-" => (a - b).to_bits(),
                    "*" => (a * b).to_bits(),
                    "/" => (a / b).to_bits(),
                    "%" => (a % b).to_bits(),
                    _ => return Err("invalid floating-point operator"),
                }
            }
            _ => return Err("invalid arithmetic operands"),
        };
        Ok(self.alloc_f64(bits))
    }

    pub(crate) fn unary(&mut self, op: &str, value: Value) -> Result<Value, &'static str> {
        if op == "!" {
            return value
                .as_bool()
                .map(|b| Value::boolean(!b))
                .ok_or("logical negation requires bool");
        }
        let object = self.object(value);
        match (op, Integer::from_value(value, self.object(value))) {
            ("-", Some(Integer::Small(number))) => return Ok(self.int_i64(-number)),
            ("~", Some(Integer::Small(number))) => return Ok(self.int_i64(!number)),
            ("-", Some(Integer::Large(number))) => return Ok(self.int(-number).into()),
            ("~", Some(Integer::Large(number))) => return Ok(self.int(!number).into()),
            _ => {}
        }
        if op == "-"
            && let Some(f) = value.as_f32()
        {
            return Ok(Value::from_f32(-f));
        }
        let bits = match (op, object) {
            ("-", Some(ObjRef::F64(bits))) => (-f64::from_bits(bits)).to_bits(),
            _ => return Err("invalid unary operand"),
        };
        Ok(self.alloc_f64(bits))
    }
}

fn small_arithmetic(op: &str, a: i64, b: i64) -> Result<Option<i64>, &'static str> {
    if b == 0 && matches!(op, "/" | "%") {
        return Err("integer division by zero");
    }
    if b < 0 && matches!(op, "<<" | ">>") {
        return Err("negative shift count");
    }
    // Two signed 63-bit operands can add or subtract without overflowing i64.
    // Division of the smallest inline value by -1 also fits in i64.
    Ok(match op {
        "+" => Some(a + b),
        "-" => Some(a - b),
        "*" => a.checked_mul(b),
        "/" => Some(a / b),
        "%" => Some(a % b),
        "&" => Some(a & b),
        "|" => Some(a | b),
        "^" => Some(a ^ b),
        "<<" if b < 63 => a.checked_mul(1_i64 << b),
        "<<" => None,
        ">>" => Some(a >> b.min(63)),
        _ => return Err("invalid integer operator"),
    })
}

fn big_arithmetic(op: &str, a: &BigInt, b: &BigInt) -> Result<BigInt, &'static str> {
    if b.is_zero() && matches!(op, "/" | "%") {
        return Err("integer division by zero");
    }
    if b.is_negative() && matches!(op, "<<" | ">>") {
        return Err("negative shift count");
    }
    Ok(match op {
        "+" => a + b,
        "-" => a - b,
        "*" => a * b,
        "/" => a / b,
        "%" => a % b,
        "&" => a & b,
        "|" => a | b,
        "^" => a ^ b,
        "<<" => {
            let count = b
                .to_usize()
                .filter(|&c| c <= 65_536)
                .ok_or("left shift count exceeds maximum of 65536 bits")?;
            a << count
        }
        ">>" if b.to_usize().is_none() && a.is_negative() => BigInt::from(-1),
        ">>" => a >> b.to_usize().unwrap_or(usize::MAX),
        _ => return Err("invalid integer operator"),
    })
}
