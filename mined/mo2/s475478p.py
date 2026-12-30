"""Parallel version of s475478.py (Stanley's conjecture only: f(m_lam) m-positive), exact integers.
Usage: python3 s475478p.py nmin nmax workers
"""
import sys, time
from multiprocessing import Pool
import numpy as np
sys.setrecursionlimit(10000)
from s475478 import partitions, conj, coef_e_in_monomial

G = {}

def init(Mo, Cm, P):
    G['Mo'] = Mo; G['Cm'] = Cm; G['P'] = P

def work(li):
    Mo, Cm, P = G['Mo'], G['Cm'], G['P']
    p = len(P)
    A = Mo * Cm[li].reshape(p, 1)
    K = Mo.T.dot(A)
    mn = min(K.flat)
    zeros = sum(1 for v in K.flat if v == 0)
    negs = [(P[a], P[b], K[a][b]) for a in range(p) for b in range(p) if K[a][b] < 0][:5] if mn < 0 else []
    return li, mn, zeros, negs

def run(n, workers):
    t0 = time.time()
    P = list(partitions(n)); P.reverse()
    p = len(P); idx = {q: i for i, q in enumerate(P)}
    M = [[coef_e_in_monomial(mu, nu) for nu in P] for mu in P]
    c = [None] * p
    for li, lam in enumerate(P):
        vec = [0] * p
        lc = idx[conj(lam)]
        vec[lc] += 1
        row = M[lc]
        assert row[li] == 1
        for ni in range(p):
            if ni != li and row[ni] != 0:
                assert ni < li
                cv = c[ni]; coefv = row[ni]
                for t in range(p):
                    if cv[t]:
                        vec[t] -= coefv * cv[t]
        c[li] = vec
    Mo = np.array(M, dtype=object); Cm = np.array(c, dtype=object)
    I = Cm.dot(Mo)
    assert all(I[i][j] == (1 if i == j else 0) for i in range(p) for j in range(p))
    t1 = time.time()
    with Pool(workers, initializer=init, initargs=(Mo, Cm, P)) as pool:
        res = pool.map(work, range(p), chunksize=1)
    mn = min(r[1] for r in res)
    neg = [r for r in res if r[1] < 0]
    print(f"n={n} p={p} min coeff over all f(m_lam) = {mn}; lambdas with a negative coeff: {len(neg)}; "
          f"setup {t1-t0:.1f}s total {time.time()-t0:.1f}s", flush=True)
    for r in neg[:10]:
        print("  NEG", P[r[0]], r[3], flush=True)

if __name__ == '__main__':
    a, b, w = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    for n in range(a, b + 1):
        run(n, w)
