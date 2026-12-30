#![no_main]

use lang_driver::{
    Compiler,
    fix::{FixOptions, fix_virtual_package},
};
use lang_test::{Unit, VirtualPackage};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.budget = Some(256);
    pkg.insert("pkg/main.ril".into(), data.to_vec());

    let compiler = Compiler::default();
    let opts = FixOptions {
        max_passes: 4,
        ..FixOptions::default()
    };
    let lint_cfg = lang_lint::LintConfig::default();
    let r1 = fix_virtual_package(&compiler, &mut pkg, &opts, &lint_cfg);
    assert!(!r1.oscillated, "fix_virtual_package oscillated on pass 1");

    // Second run on fixed output must not oscillate or crash.
    let r2 = fix_virtual_package(&compiler, &mut pkg, &opts, &lint_cfg);
    assert!(!r2.oscillated, "fix_virtual_package oscillated on pass 2");
});
