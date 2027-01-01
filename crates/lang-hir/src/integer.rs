//! Integer arithmetic is independent of the representation of a static
//! value. Both the typed evaluator and deferred template construction use it.
use num_bigint::{BigInt, Sign};

pub fn integer_arithmetic(op: &str, left: BigInt, right: BigInt) -> Result<BigInt, &'static str> {
    if right == BigInt::ZERO && matches!(op, "/" | "%") {
        return Err("integer division by zero");
    }
    if right.sign() == Sign::Minus && matches!(op, "<<" | ">>") {
        return Err("negative shift count");
    }
    Ok(match op {
        "+" => left + right,
        "-" => left - right,
        "*" => left * right,
        "/" => left / right,
        "%" => left % right,
        "&" => left & right,
        "|" => left | right,
        "^" => left ^ right,
        "<<" => {
            let count = usize::try_from(&right)
                .ok()
                .filter(|&c| c <= 65_536)
                .ok_or("left shift count exceeds maximum of 65536 bits")?;
            left << count
        }
        ">>" => {
            if let Ok(count) = usize::try_from(&right) {
                left >> count
            } else if left.sign() == Sign::Minus {
                BigInt::from(-1)
            } else {
                BigInt::ZERO
            }
        }
        _ => return Err("invalid integer operator"),
    })
}
