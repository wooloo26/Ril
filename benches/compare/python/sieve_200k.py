# Reference Python 3 implementation of sieve_200k
def main():
    limit = 200_000
    is_prime = [True] * limit
    is_prime[0] = False
    is_prime[1] = False
    p = 2
    while p * p < limit:
        if is_prime[p]:
            for m in range(p * p, limit, p):
                is_prime[m] = False
        p += 1
    assert sum(is_prime) == 17984

if __name__ == "__main__":
    main()
