// Reference Rust implementation of map_insert_lookup_10k (std::collections::HashMap, rustc -O)
use std::collections::HashMap;
use std::hint::black_box;

fn main() {
    let n = black_box(10_000i64);
    let mut m: HashMap<i64, i64> = HashMap::new();
    for i in 0..n {
        m.insert(i, i * 3 + 1);
    }
    let mut acc = 0i64;
    for j in 0..n {
        if let Some(&v) = m.get(&j) {
            acc += v;
        }
    }
    assert_eq!(black_box(acc), 149_995_000);
}
