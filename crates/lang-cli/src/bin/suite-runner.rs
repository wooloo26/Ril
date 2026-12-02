#![forbid(unsafe_code)]

use std::{path::PathBuf, sync::Arc};

use lang_driver::Driver;

fn main() {
    if let Some(status) = lang_driver::worker_entry() {
        std::process::exit(status);
    }
    let root = std::env::var_os("TEST_ROOT").map_or_else(|| PathBuf::from("tests"), PathBuf::from);
    lang_test::run_harness(&root, Arc::new(Driver))
}
