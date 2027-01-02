#![no_main]

use lang_driver::{CompileOptions, Driver, OptLevel};
use lang_test::{Unit, VirtualPackage};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.budget = Some(512);
    pkg.insert("pkg/main.ril".into(), data.to_vec());
    let base = Driver.with_options(CompileOptions {
        opt_stack_promote: false,
        opt_level: OptLevel::None,
    });
    let opt = Driver.with_options(CompileOptions {
        opt_stack_promote: true,
        opt_level: OptLevel::Speed,
    });
    let base_mir = base.lower(&pkg);
    let opt_mir = opt.lower(&pkg);
    assert_eq!(
        base_mir.is_ok(),
        opt_mir.is_ok(),
        "MIR lowering Ok/Err mismatch between None/unpromoted and Speed/promoted"
    );
    if let (Ok(m0), Ok(m1)) = (base_mir, opt_mir) {
        let obj0 = lang_cgen_native::object_with_opt(&m0, lang_cgen_native::OptLevel::None);
        let obj1 = lang_cgen_native::object_with_opt(&m1, lang_cgen_native::OptLevel::Speed);
        assert_eq!(
            obj0.is_ok(),
            obj1.is_ok(),
            "Cranelift codegen Ok/Err mismatch between None and Speed"
        );
        let text = std::str::from_utf8(data).unwrap_or("");
        if !text.contains("recur")
            && !text.contains("std/file")
            && !text.contains("std/process")
            && !text.contains("std/env")
            && !text.contains("std/platform")
            && !text.contains("Io::read")
            && !text.contains("File::")
            && !text.contains("Process::")
            && !text.contains("Env::")
            && !text.contains("Panic::abort")
        {
            if let (Ok(r0), Ok(r1)) = (
                lang_cgen_native::jit_captured_with_opt(
                    &m0,
                    lang_cgen_native::OptLevel::None,
                    false,
                ),
                lang_cgen_native::jit_captured_with_opt(
                    &m1,
                    lang_cgen_native::OptLevel::Speed,
                    false,
                ),
            ) {
                assert_eq!(
                    r0, r1,
                    "JIT output mismatch between None/unpromoted and Speed/promoted"
                );
            }
        }
    }
});
