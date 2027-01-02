#[derive(Clone, Copy)]
struct Pt {
    x: u32,
    y: u32,
}

fn run_batch(arena: &mut Vec<Pt>) -> u32 {
    arena.clear();
    for k in 0u32..1000 {
        arena.push(Pt { x: k, y: k * 3 + 1 });
    }
    let mut acc = 0u32;
    for p in arena.iter() {
        acc += (p.x + p.y) & 0xFFFF;
    }
    arena.clear();
    acc
}

fn main() {
    let mut arena = Vec::with_capacity(1024);
    let mut total = 0u32;
    for _ in 0..100 {
        total = total.wrapping_add(run_batch(&mut arena));
    }
    if total != 199_900_000 || !arena.is_empty() {
        std::process::exit(1);
    }
}
