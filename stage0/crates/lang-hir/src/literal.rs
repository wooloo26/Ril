//! Literal decoding shared by ordinary static evaluation and syntax construction.
use num_bigint::BigInt;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LiteralError {
    Invalid,
    Overflow,
}

pub fn integer(text: &str) -> Result<BigInt, LiteralError> {
    let invalid = LiteralError::Invalid;
    let (negative, digits) = text
        .strip_prefix('-')
        .map_or((false, text), |rest| (true, rest));
    let (base, digits) = match digits.get(..2) {
        Some("0x" | "0X") => (16, digits.get(2..).ok_or(invalid)?),
        Some("0o" | "0O") => (8, digits.get(2..).ok_or(invalid)?),
        Some("0b" | "0B") => (2, digits.get(2..).ok_or(invalid)?),
        _ => (10, digits),
    };
    let int = BigInt::parse_bytes(digits.replace('_', "").as_bytes(), base).ok_or(invalid)?;
    Ok(if negative { -int } else { int })
}

pub fn character(text: &str) -> Result<BigInt, LiteralError> {
    let invalid = LiteralError::Invalid;
    let body = text
        .strip_prefix('\'')
        .and_then(|s| s.strip_suffix('\''))
        .ok_or(invalid)?;
    Ok(BigInt::from(u32::from(decode_char(body)?)))
}

fn decode_char(body: &str) -> Result<char, LiteralError> {
    let invalid = LiteralError::Invalid;
    let mut chars = body.chars();
    let ch = match chars.next().ok_or(invalid)? {
        '\\' => match chars.next().ok_or(invalid)? {
            '\\' => '\\',
            '\'' => '\'',
            '"' => '"',
            'n' => '\n',
            'r' => '\r',
            't' => '\t',
            '0' => '\0',
            'u' if chars.next() == Some('{') => {
                let mut value = 0_u32;
                let mut digits = 0_u32;
                loop {
                    let next = chars.next().ok_or(invalid)?;
                    if next == '}' {
                        break;
                    }
                    digits += 1;
                    if digits > 6 {
                        return Err(invalid);
                    }
                    value = (value * 16) + next.to_digit(16).ok_or(invalid)?;
                }
                if digits == 0 {
                    return Err(invalid);
                }
                char::from_u32(value).ok_or(invalid)?
            }
            _ => return Err(invalid),
        },
        scalar => scalar,
    };
    if chars.next().is_some() {
        return Err(invalid);
    }
    Ok(ch)
}

pub fn raw_body(source: &str) -> Result<&str, LiteralError> {
    let (hashes, body) = source.split_once('"').ok_or(LiteralError::Invalid)?;
    body.strip_suffix(hashes)
        .and_then(|s| s.strip_suffix('"'))
        .ok_or(LiteralError::Invalid)
}

pub fn decode_text(text: &str, bytes: bool) -> Result<Vec<u8>, LiteralError> {
    let invalid = LiteralError::Invalid;
    let mut chars = text.chars();
    let mut result = Vec::new();
    while let Some(ch) = chars.next() {
        let scalar = match ch {
            '\\' => match chars.next().ok_or(invalid)? {
                '\\' => '\\',
                '"' => '"',
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                '0' => '\0',
                'x' if bytes => {
                    let high = chars.next().and_then(|n| n.to_digit(16)).ok_or(invalid)?;
                    let low = chars.next().and_then(|n| n.to_digit(16)).ok_or(invalid)?;
                    result.push(u8::try_from(high * 16 + low).map_err(|_| invalid)?);
                    continue;
                }
                'u' if chars.next() == Some('{') => {
                    let mut value = 0_u32;
                    loop {
                        let next = chars.next().ok_or(invalid)?;
                        if next == '}' {
                            break;
                        }
                        value = (value * 16) + next.to_digit(16).ok_or(invalid)?;
                    }
                    char::from_u32(value).ok_or(invalid)?
                }
                _ => return Err(invalid),
            },
            '{' | '}' if !bytes => {
                if chars.next() != Some(ch) {
                    return Err(invalid);
                }
                ch
            }
            _ => ch,
        };
        result.extend_from_slice(scalar.encode_utf8(&mut [0; 4]).as_bytes());
    }
    Ok(result)
}
