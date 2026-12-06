// Reference C implementation of spectral_norm_200 (gcc -O3 -lm)
#include <assert.h>
#include <math.h>
#include <stdlib.h>

static inline double eval_a(int i, int j) {
    int ij = i + j;
    return 1.0 / (double)((ij * (ij + 1)) / 2 + i + 1);
}

static void mul_av(int n, const double *v, double *out) {
    for (int i = 0; i < n; i++) {
        double sum = 0.0;
        for (int j = 0; j < n; j++) sum += eval_a(i, j) * v[j];
        out[i] = sum;
    }
}

static void mul_atv(int n, const double *v, double *out) {
    for (int i = 0; i < n; i++) {
        double sum = 0.0;
        for (int j = 0; j < n; j++) sum += eval_a(j, i) * v[j];
        out[i] = sum;
    }
}

static void mul_atav(int n, const double *v, double *tmp, double *out) {
    mul_av(n, v, tmp);
    mul_atv(n, tmp, out);
}

int main(void) {
    const int n = 200;
    double *u = (double *)malloc((size_t)n * sizeof(double));
    double *v = (double *)calloc((size_t)n, sizeof(double));
    double *tmp = (double *)calloc((size_t)n, sizeof(double));
    for (int i = 0; i < n; i++) u[i] = 1.0;

    for (int iter = 0; iter < 10; iter++) {
        mul_atav(n, u, tmp, v);
        mul_atav(n, v, tmp, u);
    }

    double vbv = 0.0, vv = 0.0;
    for (int i = 0; i < n; i++) {
        vbv += u[i] * v[i];
        vv += v[i] * v[i];
    }
    double ans = sqrt(vbv / vv);
    free(u);
    free(v);
    free(tmp);
    assert(ans > 1.27422 && ans < 1.27423);
    return 0;
}
