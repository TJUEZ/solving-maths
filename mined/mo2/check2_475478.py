# Independent check of s475478 for small n: build e_mu(x), e_mu(y) as explicit polynomials in N = n variables each,
# invert the e->m transition by Fraction Gaussian elimination, expand f(m_lam) = sum_mu c[lam][mu] e_mu(x) e_mu(y)
# as an explicit polynomial in 2N variables and compare all coefficients x^nu y^rho with the fast formula.
import itertools
from fractions import Fraction
import numpy as np
from s475478 import partitions, conj, coef_e_in_monomial

def esym(k, N):
    return {tuple(1 if i in S else 0 for i in range(N)): 1 for S in itertools.combinations(range(N), k)}
def mul(a, b):
    r = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = tuple(x + y for x, y in zip(ka, kb)); r[k] = r.get(k, 0) + va * vb
    return r
def inv(M):
    n = len(M); A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        pv = A[c][c]; A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]
for n in range(1, 6):
    N = n
    P = list(partitions(n))
    epoly = {}
    for mu in P:
        poly = {tuple([0] * N): 1}
        for k in mu: poly = mul(poly, esym(k, N))
        epoly[mu] = poly
    key = lambda nu: tuple(list(nu) + [0] * (N - len(nu)))
    M = [[epoly[mu].get(key(nu), 0) for nu in P] for mu in P]
    C = inv(M)     # m = C e  (rows: lam, cols: mu)
    for li, lam in enumerate(P):
        # explicit f(m_lam) coefficient of x^nu y^rho
        for nu in P:
            for rho in P:
                val = sum(C[li][mi] * epoly[mu].get(key(nu), 0) * epoly[mu].get(key(rho), 0) for mi, mu in enumerate(P))
                # fast formula from s475478 (its own M via coef_e_in_monomial and its own ordering)
                fast = sum(C[li][mi] * coef_e_in_monomial(mu, nu) * coef_e_in_monomial(mu, rho) for mi, mu in enumerate(P))
                assert val == fast
    # compare minimum with s475478's run (recompute via its pipeline)
    import io, contextlib
    from s475478 import run
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf): run(n)
    mins = min(sum(C[li][mi] * epoly[mu].get(key(nu), 0) * epoly[mu].get(key(rho), 0) for mi, mu in enumerate(P))
               for li in range(len(P)) for nu in P for rho in P)
    print(n, "explicit-polynomial min coeff", mins, "| fast pipeline:", buf.getvalue().splitlines()[0])
