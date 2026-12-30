#![no_main]

use lang_driver::{CompileOptions, Driver, OptLevel};
use lang_test::{Unit, VirtualPackage};
use libfuzzer_sys::fuzz_target;

fn gen_expr(bytes: &[u8], pos: &mut usize, depth: usize) -> String {
    if depth == 0 || *pos >= bytes.len() {
        let v = i64::from(bytes.get(*pos).copied().unwrap_or(1) as i8);
        *pos = pos.saturating_add(1);
        return v.to_string();
    }
    let tag = bytes[*pos] % 7;
    *pos += 1;
    match tag {
        0..=2 => {
            let lhs = gen_expr(bytes, pos, depth - 1);
            let rhs = gen_expr(bytes, pos, depth - 1);
            let op = match tag {
                0 => "+",
                1 => "-",
                _ => "*",
            };
            format!("({lhs} {op} {rhs})")
        }
        3 => {
            let a = gen_expr(bytes, pos, depth - 1);
            let b = gen_expr(bytes, pos, depth - 1);
            let t = gen_expr(bytes, pos, depth - 1);
            let f = gen_expr(bytes, pos, depth - 1);
            format!("(if ({a}) < ({b}) {{ {t} }} else {{ {f} }})")
        }
        4 => {
            let x = gen_expr(bytes, pos, depth - 1);
            let y = gen_expr(bytes, pos, depth - 1);
            format!("(.{{ a: {x}, b: {y} }}.a + 1)")
        }
        5 => {
            let x = gen_expr(bytes, pos, depth - 1);
            let y = gen_expr(bytes, pos, depth - 1);
            format!("(({x}, {y}).1 - ({x}, {y}).0)")
        }
        _ => {
            let x = gen_expr(bytes, pos, depth - 1);
            format!("match {x} {{ 0 -> 1; v -> v + 2 }}")
        }
    }
}

fuzz_target!(|data: &[u8]| {
    if data.is_empty() {
        return;
    }
    let mut pos = 0usize;
    let body = gen_expr(data, &mut pos, 3);
    // Compares CTFE (`meta let EXPECTED = compute()`) directly against JIT `-O0` and JIT `-O2 --opt-stack-promote`.
    let src = format!(
        "use std/io\nuse std/os\nfn compute() -> int {{\n    {body}\n}}\nmeta let EXPECTED: int = compute()\nfn main() @io -> () {{\n    with Os::host()\n    let got = compute()\n    if got != EXPECTED {{ panic(\"ctfe/jit mismatch\") }}\n    Io::println(\"{{got}}\")\n}}\n"
    );

    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.budget = Some(512);
    pkg.insert("pkg/main.ril".into(), src.as_bytes().to_vec());

    let c0 = Driver.with_options(CompileOptions {
        opt_stack_promote: false,
        opt_level: OptLevel::None,
    });
    let c2 = Driver.with_options(CompileOptions {
        opt_stack_promote: true,
        opt_level: OptLevel::Speed,
    });
    let (Ok(m0), Ok(m2)) = (c0.lower(&pkg), c2.lower(&pkg)) else {
        return;
    };
    let r0 = lang_cgen_native::jit_captured_with_opt(&m0, lang_cgen_native::OptLevel::None, false);
    let r2 = lang_cgen_native::jit_captured_with_opt(&m2, lang_cgen_native::OptLevel::Speed, false);
    assert_eq!(r0, r2, "CTFE/JIT -O0 vs -O2 mismatch for:\n{src}");
});
