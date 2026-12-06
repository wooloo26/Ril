// Reference Rust implementation of sieve_200k (rustc -O)
use std::hint::black_box;

fn main() {
    let limit = black_box(200_000usize);
    let mut is_prime = vec![true; limit];
    is_prime[0] = false;
    is_prime[1] = false;
    let mut p = 2;
    while p * p < limit {
        if is_prime[p] {
            let mut m = p * p;
            while m < limit {
                is_prime[m] = false;
                m += p;
            }
        }
        p += 1;
    }
    let count = is_prime.iter().filter(|&&x| x).count();
    assert_eq!(black_box(count), 17984);
}
