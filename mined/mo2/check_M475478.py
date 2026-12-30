# independent check of M[mu][nu] = coeff of x^nu in e_mu, by brute-force polynomial multiplication (small n)
import itertools, sys
from s475478 import partitions, coef_e_in_monomial
def esym(k, N):
    d = {}
    for S in itertools.combinations(range(N), k):
        e = [0]*N
        for i in S: e[i] = 1
        d[tuple(e)] = 1
    return d
def mul(a, b):
    r = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = tuple(x+y for x, y in zip(ka, kb)); r[k] = r.get(k, 0) + va*vb
    return r
for n in range(1, 8):
    N = n
    for mu in partitions(n):
        poly = {tuple([0]*N): 1}
        for k in mu: poly = mul(poly, esym(k, N))
        for nu in partitions(n):
            key = tuple(list(nu) + [0]*(N-len(nu)))
            assert poly.get(key, 0) == coef_e_in_monomial(mu, nu), (mu, nu)
    print("M ok for n =", n)
