# Reference Python 3 implementation of spectral_norm_200
import math

def eval_a(i, j):
    ij = i + j
    return 1.0 / ((ij * (ij + 1)) // 2 + i + 1)

def mul_av(v, out):
    n = len(v)
    for i in range(n):
        s = 0.0
        for j in range(n):
            s += eval_a(i, j) * v[j]
        out[i] = s

def mul_atv(v, out):
    n = len(v)
    for i in range(n):
        s = 0.0
        for j in range(n):
            s += eval_a(j, i) * v[j]
        out[i] = s

def mul_atav(v, tmp, out):
    mul_av(v, tmp)
    mul_atv(tmp, out)

def main():
    n = 200
    u = [1.0] * n
    v = [0.0] * n
    tmp = [0.0] * n
    for _ in range(10):
        mul_atav(u, tmp, v)
        mul_atav(v, tmp, u)
    vbv = sum(u[i] * v[i] for i in range(n))
    vv = sum(v[i] * v[i] for i in range(n))
    ans = math.sqrt(vbv / vv)
    assert 1.27422 < ans < 1.27423

if __name__ == "__main__":
    main()
