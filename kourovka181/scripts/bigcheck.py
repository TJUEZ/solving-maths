# bigcheck.py -- Hall condition of Kourovka 18.1 for larger permutation groups,
# using only element orders (BFS enumeration, orders from cycle types).
import sys, time
import numpy as np
from math import gcd
from collections import Counter
sys.path.insert(0, '.')
from fglib import GF, factorize, divisors, phi, lcm
from amiri_checks import hall_ok, cyclic_counts


def enumerate_perm_group(gens, maxsize=3_000_000):
    N = len(gens[0])
    dt = np.uint16
    G = [np.array(g, dtype=dt) for g in gens]
    ident = np.arange(N, dtype=dt)
    seen = {ident.tobytes()}
    frontier = ident[None, :]
    allel = [ident[None, :]]
    while len(frontier):
        new = []
        for g in G:
            # x * g := apply x then g  -> (x*g)[k] = g[x[k]]
            prod = g[frontier]
            for row in prod:
                b = row.tobytes()
                if b not in seen:
                    seen.add(b)
                    new.append(row)
        if len(seen) > maxsize:
            raise ValueError('too large')
        frontier = np.array(new, dtype=dt) if new else np.zeros((0, N), dtype=dt)
        if len(new):
            allel.append(frontier)
    return np.concatenate(allel, axis=0)


def perm_orders(E):
    """orders of permutations (rows of E) via cycle lengths."""
    n, N = E.shape
    orders = np.ones(n, dtype=np.int64)
    visited = np.zeros((n, N), dtype=bool)
    ar = np.arange(n)
    for start in range(N):
        # cycle length of 'start' in each permutation, only where not visited
        mask = ~visited[:, start]
        if not mask.any():
            continue
        idx = ar[mask]
        cur = E[idx, start].astype(np.int64)
        length = np.ones(len(idx), dtype=np.int64)
        visited[idx, start] = True
        active = cur != start
        while active.any():
            ia = np.nonzero(active)[0]
            visited[idx[ia], cur[ia]] = True
            cur[ia] = E[idx[ia], cur[ia]]
            length[ia] += 1
            active = cur != start
        orders[idx] = np.lcm(orders[idx], length)
    return orders


def proj_line_group(q, kind):
    """PSL/PGL/PGammaL(2,q) on the projective line {0..q-1, inf=q}."""
    F = GF(q)
    INF = q

    def mob(a, b, c, d):  # x -> (a x + b)/(c x + d)
        perm = []
        for x in range(q + 1):
            if x == INF:
                num, den = a, c
            else:
                num = F.add(F.mul(a, x), b)
                den = F.add(F.mul(c, x), d)
            if den == 0:
                perm.append(INF)
            else:
                perm.append(F.mul(num, F.invs[den]))
        return perm
    w = F.prim
    gens = [mob(1, 1, 0, 1), mob(F.mul(w, w), 0, 0, 1), mob(0, F.neg[1], 1, 0)]
    # extra additive generators for prime powers (translations by a basis)
    for b in range(1, q):
        gens.append(mob(1, b, 0, 1))
    if kind in ('PGL', 'PGammaL'):
        gens.append(mob(w, 0, 0, 1))
    if kind == 'PGammaL' and F.k > 1:
        fr = []
        for x in range(q + 1):
            if x == INF:
                fr.append(INF)
            else:
                y = 1
                for _ in range(F.p):
                    y = F.mul(y, x)
                fr.append(y if x != 0 else 0)
        gens.append(fr)
    return gens


def psl3_points(q, kind='PSL'):
    """PSL(3,q) (or PGL) acting on points of PG(2,q)."""
    F = GF(q)
    pts = []
    for a in range(q):
        for b in range(q):
            pts.append((1, a, b))
    for b in range(q):
        pts.append((0, 1, b))
    pts.append((0, 0, 1))
    index = {p: i for i, p in enumerate(pts)}

    def norm(v):
        for c in v:
            if c != 0:
                inv = F.invs[c]
                return tuple(F.mul(inv, x) for x in v)
        raise ValueError

    def act(M):
        perm = []
        for p in pts:
            v = tuple(F.add(F.add(F.mul(M[r][0], p[0]), F.mul(M[r][1], p[1])), F.mul(M[r][2], p[2])) for r in range(3))
            perm.append(index[norm(v)])
        return perm
    gens = []
    for i in range(3):
        for j in range(3):
            if i != j:
                for t in range(1, q):
                    M = [[1 if r == c else 0 for c in range(3)] for r in range(3)]
                    M[i][j] = t
                    gens.append(act(M))
    if kind == 'PGL':
        w = F.prim
        M = [[w, 0, 0], [0, 1, 0], [0, 0, 1]]
        gens.append(act(M))
    return gens


def cyc_perm(cycles, N, one_based=True):
    p = list(range(N))
    for c in cycles:
        c = [x - 1 for x in c] if one_based else c
        for k in range(len(c)):
            p[c[k]] = c[(k + 1) % len(c)]
    return p


def sym_gens(m):
    return [cyc_perm([[1, 2]], m), cyc_perm([list(range(1, m + 1))], m)]


def alt_gens(m):
    return [cyc_perm([[1, 2, k]], m) for k in range(3, m + 1)]


def wreath_gens(base_gens, Nb, k, top_gens):
    """base group on Nb points, wreath with a permutation group on k points (top_gens on range(k))."""
    N = Nb * k
    gens = []
    for g in base_gens:
        p = list(range(N))
        for x in range(Nb):
            p[x] = g[x]
        gens.append(p)
    for t in top_gens:
        p = [0] * N
        for blk in range(k):
            for x in range(Nb):
                p[blk * Nb + x] = t[blk] * Nb + x
        gens.append(p)
    return gens


def direct_gens(gens1, N1, gens2, N2):
    gens = []
    for g in gens1:
        gens.append(list(g) + [N1 + x for x in range(N2)])
    for g in gens2:
        gens.append(list(range(N1)) + [N1 + x for x in g])
    return gens


def M11():
    return [cyc_perm([list(range(1, 12))], 11), cyc_perm([[3, 7, 11, 8], [4, 10, 5, 6]], 11)]


def M12():
    return [cyc_perm([list(range(1, 12))], 12), cyc_perm([[3, 7, 11, 8], [4, 10, 5, 6]], 12),
            cyc_perm([[1, 12], [2, 11], [3, 6], [4, 8], [5, 9], [7, 10]], 12)]


def run(name, gens, log, expected=None):
    t0 = time.time()
    E = enumerate_perm_group(gens)
    n = len(E)
    o = perm_orders(E)
    oc = Counter(int(x) for x in o)
    ok = hall_ok(dict(oc), cyclic_counts(n))
    s = '%-26s n=%8d  %s  Hall(18.1)=%s  orders=%s  (%.1fs)' % (name, n, '' if expected is None else ('size-ok' if n == expected else 'SIZE MISMATCH exp %d' % expected),
                                                          ok, sorted(oc.items()), time.time() - t0)
    log(s)
    return ok


if __name__ == '__main__':
    out = open('bigcheck.log', 'a')

    def log(s):
        print(s)
        out.write(s + '\n')
        out.flush()
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    jobs = []
    jobs.append(('M11', M11(), 7920))
    jobs.append(('M12', M12(), 95040))
    jobs.append(('A8', alt_gens(8), 20160))
    jobs.append(('S8', sym_gens(8), 40320))
    jobs.append(('A9', alt_gens(9), 181440))
    jobs.append(('PSL(3,3)', psl3_points(3), 5616))
    jobs.append(('PSL(3,4)', psl3_points(4), 20160))
    jobs.append(('PGL(3,4)', psl3_points(4, 'PGL'), 60480))
    jobs.append(('PSL(3,5)', psl3_points(5), 372000))
    for q in [8, 9, 16, 25, 27, 32, 49]:
        jobs.append(('PGammaL(2,%d)' % q, proj_line_group(q, 'PGammaL'), None))
    for q in [16, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64 if False else 67, 71, 73, 79, 81 if False else 83]:
        try:
            jobs.append(('PSL(2,%d)' % q, proj_line_group(q, 'PSL'), None))
            jobs.append(('PGL(2,%d)' % q, proj_line_group(q, 'PGL'), None))
        except Exception as ex:
            log('skip q=%d %s' % (q, ex))
    a5 = alt_gens(5)
    s5 = sym_gens(5)
    jobs.append(('A5 wr C2', wreath_gens(a5, 5, 2, [[1, 0]]), 7200))
    jobs.append(('S5 wr C2', wreath_gens(s5, 5, 2, [[1, 0]]), 28800))
    jobs.append(('A5 x A5', direct_gens(a5, 5, a5, 5), 3600))
    jobs.append(('A5 x S5', direct_gens(a5, 5, s5, 5), 7200))
    jobs.append(('A5 x A6', direct_gens(a5, 5, alt_gens(6), 6), 21600))
    jobs.append(('A5 x PSL(2,7)', direct_gens(a5, 5, proj_line_group(7, 'PSL'), 8), 10080))
    jobs.append(('A5 wr C3', wreath_gens(a5, 5, 3, [[1, 2, 0]]), 648000))
    jobs.append(('A6.2^2=PGammaL(2,9)', proj_line_group(9, 'PGammaL'), 1440))
    jobs.append(('S7', sym_gens(7), 5040))
    jobs.append(('S6', sym_gens(6), 720))
    jobs.append(('A10', alt_gens(10), 1814400))
    bad = 0
    for name, gens, exp in jobs:
        if which != 'all' and which not in name:
            continue
        try:
            if not run(name, gens, log, exp):
                bad += 1
        except Exception as ex:
            log('%s failed: %s' % (name, ex))
    log('done, Hall failures: %d' % bad)
