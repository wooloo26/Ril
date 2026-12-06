// Reference C implementation of sieve_200k (gcc -O3)
#include <assert.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>

int main(void) {
    const int limit = 200000;
    bool *is_prime = (bool *)malloc((size_t)limit * sizeof(bool));
    memset(is_prime, 1, (size_t)limit);
    is_prime[0] = false;
    is_prime[1] = false;

    for (int p = 2; p * p < limit; p++) {
        if (is_prime[p]) {
            for (int m = p * p; m < limit; m += p) {
                is_prime[m] = false;
            }
        }
    }

    int count = 0;
    for (int i = 0; i < limit; i++) {
        if (is_prime[i]) count++;
    }
    free(is_prime);
    assert(count == 17984);
    return 0;
}
