// Reference C implementation of smallint_loop_1m (gcc -O3)
#include <assert.h>
#include <stdint.h>

int main(void) {
    volatile int64_t end = 1000000;
    int64_t n = end;
    int64_t acc = 0;
    for (int64_t i = 0; i < n; i++) {
        acc += (i & 7) - (i & 3);
    }
    assert(acc > 0);
    return (int)(acc == 0);
}
