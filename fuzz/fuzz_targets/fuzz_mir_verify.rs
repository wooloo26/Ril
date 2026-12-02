#![no_main]

use lang_driver::{CompileOptions, Driver};
use lang_test::{Stage, Unit, VirtualPackage};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.budget = Some(512);
    pkg.insert("pkg/main.ril".into(), data.to_vec());
    let compiler = Driver.with_options(CompileOptions {
        opt_stack_promote: true,
        ..CompileOptions::default()
    });
    let _ = compiler.check(&pkg, Stage::Mir);
});
