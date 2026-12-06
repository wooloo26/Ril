# Reference Python 3 implementation of binary_trees_14
def make_tree(depth):
    if depth <= 0:
        return None
    return (make_tree(depth - 1), make_tree(depth - 1))

def check_tree(t):
    if t is None:
        return 1
    return 1 + check_tree(t[0]) + check_tree(t[1])

def main():
    min_depth = 4
    max_depth = 14
    stretch_depth = max_depth + 1

    assert check_tree(make_tree(stretch_depth)) == 65535
    long_lived = make_tree(max_depth)

    total_checks = 0
    for depth in range(min_depth, max_depth + 1, 2):
        iterations = 1 << (max_depth - depth + min_depth)
        s = 0
        for _ in range(iterations):
            s += check_tree(make_tree(depth))
        total_checks += s

    assert check_tree(long_lived) == 32767
    assert total_checks > 0

if __name__ == "__main__":
    main()
