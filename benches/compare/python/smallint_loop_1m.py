# Reference Python 3 implementation of smallint_loop_1m
def main():
    acc = 0
    for i in range(1_000_000):
        acc += (i & 7) - (i & 3)
    assert acc > 0

if __name__ == "__main__":
    main()
