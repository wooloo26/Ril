#include <stdio.h>

extern int ril_run_freestanding_tests(void);

int main(void) {
    int rc = ril_run_freestanding_tests();
    if (rc != 0) {
        fprintf(stderr, "[FAIL] test_freestanding: step %d failed\n", rc);
        return 1;
    }
    printf("[PASS] test_freestanding: 6 freestanding suites\n");
    return 0;
}
