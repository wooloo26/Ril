//! Slow, independent layout checks. Compile the real domain macros, then
//! compare their native outputs with ordinary integer division and remainder.
#![cfg(feature = "native")]
#![forbid(unsafe_code)]

use std::fmt::Write as _;

use lang_driver::{CompileOptions, Compiler};
use lang_test::{Unit, VirtualPackage};

fn execute(source: &str) -> Result<(), String> {
    let mut package = VirtualPackage::new(Unit::Bin);
    package.insert(package.entry.clone(), source.as_bytes().to_vec());
    let status = Compiler::incremental(CompileOptions::default())
        .execute_jit_in_process(&package)
        .map_err(|errors| format!("{errors:?}"))?;
    assert_eq!(status, 0);
    Ok(())
}

#[test]
#[ignore = "compile all 128 ordered byte partitions and execute 32768 vectors"]
fn all_ordered_byte_partitions() -> Result<(), String> {
    let mut source = String::new();
    let mut checks = String::new();
    // Every one of the seven internal boundaries may be present or absent.
    for boundaries in 0..128u32 {
        let mut widths = vec![];
        let mut current = 1;
        for edge in 0..7 {
            if boundaries & (1 << edge) != 0 {
                widths.push(current);
                current = 1;
            } else {
                current += 1;
            }
        }
        widths.push(current);
        let layout = widths
            .iter()
            .map(u32::to_string)
            .collect::<Vec<_>>()
            .join(" | ");
        writeln!(source, "fn partition_{boundaries}(byte: U8) -> bool {{")
            .map_err(|error| error.to_string())?;
        writeln!(
            source,
            "    let output = macro(bits(byte) {{ byte -> {layout} }})"
        )
        .map_err(|error| error.to_string())?;
        let mut remaining = 8;
        let mut assertions = Vec::new();
        for (index, width) in widths.iter().enumerate() {
            remaining -= width;
            let divisor = 2u32.pow(remaining);
            let modulus = 2u32.pow(*width);
            let field = if widths.len() == 1 {
                String::new()
            } else {
                format!(".{index}")
            };
            assertions.push(format!("output{field} == (byte / {divisor}) % {modulus}"));
        }
        writeln!(source, "    {}\n}}", assertions.join(" && "))
            .map_err(|error| error.to_string())?;
        writeln!(
            checks,
            "        if !partition_{boundaries}(byte) {{ panic(\"partition {boundaries}\") }}"
        )
        .map_err(|error| error.to_string())?;
    }
    writeln!(
        source,
        "fn main() -> () {{\n    per 0..256 as byte {{\n{checks}    }}\n}}"
    )
    .map_err(|error| error.to_string())?;
    execute(&source)
}

#[test]
#[ignore = "execute all 16777216 complete Base64 groups and both tail lengths"]
fn all_base64_groups_and_tails() -> Result<(), String> {
    execute(
        r#"
macro(bits) fn digits(first: U8, second: U8, third: U8) @no(gc)
    -> (0..64, 0..64, 0..64, 0..64) {
    first | second | third -> 6 | 6 | 6 | 6
}
macro(bits) fn tail_two(first: U8, second: U8) @no(gc) -> (0..64, 0..64, 0..64) {
    first | second | 0:2 -> 6 | 6 | 6
}
macro(bits) fn tail_one(first: U8) @no(gc) -> (0..64, 0..64) {
    first | 0:4 -> 6 | 6
}
fn main() -> () {
    per 0..16777216 as value {
        let (first, second, third, fourth) = digits(value / 65536, (value / 256) % 256, value % 256)
        if first != value / 262144 || second != (value / 4096) % 64 ||
            third != (value / 64) % 64 || fourth != value % 64 {
            panic("three bytes")
        }
    }
    per 0..65536 as value {
        let (first, second, third) = tail_two(value / 256, value % 256)
        let padded = value * 4
        if first != padded / 4096 || second != (padded / 64) % 64 || third != padded % 64 {
            panic("two bytes")
        }
    }
    per 0..256 as value {
        let (first, second) = tail_one(value)
        let padded = value * 16
        if first != padded / 64 || second != padded % 64 { panic("one byte") }
    }
}
"#,
    )
}
