// Reference Rust implementation of smallint_loop_1m (rustc -O)
use std::hint::black_box;

fn main() {
    let end = black_box(1_000_000i64);
    let mut acc = 0i64;
    for i in 0..end {
        acc += (i & 7) - (i & 3);
    }
    assert!(black_box(acc) > 0);
}
