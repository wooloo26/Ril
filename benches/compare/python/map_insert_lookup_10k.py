# Reference Python 3 implementation of map_insert_lookup_10k
def main():
    m = {}
    for i in range(10_000):
        m[i] = i * 3 + 1
    acc = 0
    for j in range(10_000):
        v = m.get(j)
        if v is not None:
            acc += v
    assert acc == 149_995_000

if __name__ == "__main__":
    main()
