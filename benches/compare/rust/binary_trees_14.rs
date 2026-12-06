// Reference Rust implementation of binary_trees_14 (Box per node, rustc -O)
use std::hint::black_box;

enum Tree {
    Leaf,
    Node(Box<Tree>, Box<Tree>),
}

fn make_tree(depth: i32) -> Tree {
    if depth <= 0 {
        Tree::Leaf
    } else {
        Tree::Node(
            Box::new(make_tree(depth - 1)),
            Box::new(make_tree(depth - 1)),
        )
    }
}

fn check_tree(t: &Tree) -> i64 {
    match t {
        Tree::Leaf => 1,
        Tree::Node(l, r) => 1 + check_tree(l) + check_tree(r),
    }
}

fn main() {
    let min_depth = 4;
    let max_depth = 14;
    let stretch_depth = max_depth + 1;

    assert_eq!(check_tree(&make_tree(stretch_depth)), 65535);
    let long_lived = make_tree(max_depth);

    let mut total_checks = 0i64;
    let mut depth = min_depth;
    while depth <= max_depth {
        let iterations = 1 << (max_depth - depth + min_depth);
        let mut sum = 0i64;
        for _ in 0..iterations {
            sum += check_tree(&make_tree(depth));
        }
        total_checks += sum;
        depth += 2;
    }

    assert_eq!(check_tree(&long_lived), 32767);
    assert!(black_box(total_checks) > 0);
}
