"""MO 475478 (Sokal / Stanley): m-positivity of f(m_lambda) and f(s_lambda), where f(e_k) = e_k(x) e_k(y).

f(m_lambda) = sum_mu c[lambda][mu] e_mu(x) e_mu(y), with m = M^{-1} e, and
coefficient of m_nu(x) m_rho(y) in f(m_lambda) = sum_mu c[lambda][mu] M[mu][nu] M[mu][rho],
where M[mu][nu] = number of 0-1 matrices with row sums mu and column sums nu (e_mu = sum_nu M[mu][nu] m_nu).
Usage: python s475478.py nmin nmax
"""
import sys
from functools import lru_cache
from math import comb
import numpy as np


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def conj(p):
    return tuple(sum(1 for x in p if x > i) for i in range(p[0])) if p else ()


def coef_e_in_monomial(mu, nu):
    """coefficient of x^nu in e_mu (mu, nu partitions)."""
    mu = tuple(mu)

    @lru_cache(maxsize=None)
    def rec(i, state):
        if i == len(mu):
            return 1 if not state else 0
        k = mu[i]
        # group state by value
        vals = []
        for v in state:
            if vals and vals[-1][0] == v:
                vals[-1][1] += 1
            else:
                vals.append([v, 1])
        total = 0
        # choose j_g from each group with sum k
        def choose(g, left, weight, newstate):
            nonlocal total
            if g == len(vals):
                if left == 0:
                    ns = tuple(sorted((x for x in newstate if x > 0), reverse=True))
                    total += weight * rec(i + 1, ns)
                return
            v, c = vals[g]
            for j in range(0, min(c, left) + 1):
                choose(g + 1, left - j, weight * comb(c, j), newstate + [v] * (c - j) + [v - 1] * j)
        choose(0, k, 1, [])
        return total

    return rec(0, tuple(nu))


def run(n):
    P = list(partitions(n))          # lex decreasing
    P.reverse()                       # lex increasing: linear extension of dominance (increasing)
    p = len(P)
    idx = {q: i for i, q in enumerate(P)}
    # M[mu][nu]
    M = [[coef_e_in_monomial(mu, nu) for nu in P] for mu in P]
    # c[lam] = coefficients of m_lam in the e basis: m_lam = e_{lam'} - sum_{nu < lam} M[lam'][nu] m_nu
    c = [None] * p
    for li, lam in enumerate(P):
        vec = [0] * p
        lc = idx[conj(lam)]
        vec[lc] += 1
        row = M[lc]
        assert row[li] == 1, (lam, row[li])
        for ni in range(p):
            if ni != li and row[ni] != 0:
                assert ni < li, (lam, P[ni])
                coefv = row[ni]
                cv = c[ni]
                for t in range(p):
                    if cv[t]:
                        vec[t] -= coefv * cv[t]
        c[li] = vec
    Mo = np.array(M, dtype=object)
    Cm = np.array(c, dtype=object)
    # sanity: c @ M == identity
    I = Cm.dot(Mo)
    assert all(I[i][j] == (1 if i == j else 0) for i in range(p) for j in range(p))
    worst = None
    negs = []
    Kall = {}
    for li, lam in enumerate(P):
        A = Mo * Cm[li].reshape(p, 1)       # diag(c) M
        K = Mo.T.dot(A)                     # K[nu][rho]
        Kall[lam] = K
        mn = min(K.flat)
        if worst is None or mn < worst[0]:
            worst = (mn, lam)
        if mn < 0:
            pos = [(P[a], P[b], K[a][b]) for a in range(p) for b in range(p) if K[a][b] < 0]
            negs.append((lam, pos[:5], len(pos)))
    print(f"n={n} p={p} Stanley f(m_lam): min coefficient {worst[0]} (at lam={worst[1]}); negative lambdas: {len(negs)}", flush=True)
    for lam, pos, cnt in negs[:10]:
        print("   NEG", lam, cnt, pos, flush=True)
    # Sokal: f(s_lam) = sum_kappa Kostka[lam][kappa] f(m_kappa); Kostka from s = K m. Compute Kostka via
    # s_lam = det(e_{lam'_i - i + j}) expanded in e basis, then times M.
    # Simpler: Kostka numbers K_{lam,kappa} = number of SSYT; compute via e-expansion of s_lam (dual JT).
    sneg = 0
    smin = None
    for lam in P:
        lc = conj(lam)
        L = len(lc)
        # dual JT: s_lam = det( e_{lc_i - i + j} )_{i,j<L}; expand determinant in e-basis by permutations
        # (L <= n, but use recursive Laplace with memo on column sets) -> dict partition->coef
        from itertools import permutations
        if L > 9:
            continue
        exp = {}
        for perm in permutations(range(L)):
            sign = 1
            # sign of perm
            seen = [False] * L
            for s in range(L):
                if not seen[s]:
                    j = s; cyc = 0
                    while not seen[j]:
                        seen[j] = True; j = perm[j]; cyc += 1
                    if cyc % 2 == 0:
                        sign = -sign
            parts = []
            ok = True
            for i in range(L):
                k = lc[i] - i + perm[i]
                if k < 0:
                    ok = False; break
                if k > 0:
                    parts.append(k)
            if not ok:
                continue
            key = tuple(sorted(parts, reverse=True))
            exp[key] = exp.get(key, 0) + sign
        vec = np.zeros(p, dtype=object)
        for key, v in exp.items():
            if v:
                vec[idx[key]] += v
        A = Mo * vec.reshape(p, 1)
        K = Mo.T.dot(A)
        mn = min(K.flat)
        if smin is None or mn < smin[0]:
            smin = (mn, lam)
        if mn < 0:
            sneg += 1
            print("   SOKAL NEG", lam, flush=True)
    print(f"n={n} Sokal f(s_lam) (shapes with lam_1 <= 9): min coefficient {smin[0]} at {smin[1]}; negative: {sneg}", flush=True)


if __name__ == "__main__":
    a, b = int(sys.argv[1]), int(sys.argv[2])
    for n in range(a, b + 1):
        run(n)
