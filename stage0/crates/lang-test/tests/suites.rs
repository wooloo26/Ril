#![forbid(unsafe_code)]

use std::{path::Path, sync::Arc};

use lang_driver::{CompileOptions, Compiler, OptLevel};

fn main() {
    if let Some(status) = lang_driver::worker_entry() {
        std::process::exit(status);
    }
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../tests");
    let opt_level = match std::env::var("OPT_LEVEL").as_deref() {
        Ok("speed") => OptLevel::Speed,
        Ok("speed_and_size") => OptLevel::SpeedAndSize,
        _ => OptLevel::None,
    };
    let options = CompileOptions {
        opt_stack_promote: std::env::var_os("OPT_STACK_PROMOTE").is_some(),
        opt_level,
    };
    let compiler = Compiler::incremental(options);
    lang_test::run_harness(&path, Arc::new(compiler))
}
