#![forbid(unsafe_code)]

use std::{path::Path, sync::Arc};

use lang_driver::{CompileOptions, Driver};

fn main() {
    if let Some(status) = lang_driver::worker_entry() {
        std::process::exit(status);
    }
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests");
    let options = CompileOptions {
        opt_stack_promote: std::env::var_os("OPT_STACK_PROMOTE").is_some(),
        ..CompileOptions::default()
    };
    lang_test::run_harness(&path, Arc::new(Driver.with_options(options)))
}
