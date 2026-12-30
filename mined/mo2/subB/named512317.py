# MO 512317: literal ratio and best-P lattice ratio for named families from Bruhn-Schaudt (arXiv 1309.3297).
#  - Hungarian family H_n (Czedli-Maroti-Schmidt): initial segment of length n of finite subsets of {1,2,...}
#    ordered by max element, then reverse colex; for n = floor(2/3 2^m) its average frequency is < n/2.
#    We also scan every initial-segment length n from 2 to 2^m.
#  - Duffus-Sands family: 2^V with |V| = 2t plus the chain V+{w1}, V+{w1,w2}, ..., V+W, |W| = 2^t.
#  - Leck-Roberts-Simpson U_k: union-closure (plus the empty set) of the first k 2-sets in colex order.
# Exact integer arithmetic; logs only for printing.  Ratio = sum_x 2^{f_x} / (|U| 2^{|F|/2}).
import math, sys
from itertools import combinations

def literal(F):
    U = 0
    for A in F: U |= A
    pts = [x for x in range(U.bit_length()) if U >> x & 1]
    cols = {}
    for x in pts:
        cols[x] = tuple(1 if A >> x & 1 else 0 for A in F)
    sep = len(set(cols.values())) == len(pts)
    S = sum(2 ** sum(c) for c in cols.values())
    lr = math.log2(S) - math.log2(len(pts)) - len(F) / 2
    return sep, len(pts), 2 ** lr

def lattice_phi(F):
    # F contains the empty set and is union-closed; lattice = (F, subset)
    Fs = set(F); n = len(F)
    U = 0
    for A in F: U |= A
    nb = U.bit_length()
    d = {}
    for b in F:
        d[b] = sum(1 for c in F if c & b == c)
    cands = set()
    for x in range(nb):
        if U >> x & 1:
            a = 0
            for A in F:
                if not A >> x & 1: a |= A
            cands.add(a)
    MI = set()
    for b in cands:
        if b == U: continue
        I = (1 << nb) - 1
        for c in F:
            if c != b and c & b == b: I &= c
        g = 0
        for e in F:
            if e & I == e: g |= e
        if g != b: MI.add(b)
    # weights 2^{n/2 - d}; work with S = sum 2^{n - d} (integer), Phi = S / (|P| 2^{n/2})
    SM = sum(2 ** (n - d[b]) for b in MI)
    opt = sorted((d[b] for b in F if b != U and b not in MI), reverse=True)
    best = (math.log2(SM) - math.log2(len(MI)), len(MI)); S = SM; k = len(MI)
    for dv in opt:
        S += 2 ** (n - dv); k += 1
        v = math.log2(S) - math.log2(k)
        if v < best[0]: best = (v, k)
    return 2 ** (best[0] - n / 2), len(MI), best[1]

def hungarian(m, n):
    subs = list(range(1 << m))
    subs.sort(key=lambda A: (A.bit_length(), -A))
    return subs[:n]

def closure(gens):
    F = {0}
    for g in gens:
        F |= {A | g for A in F}
    return sorted(F)

if __name__ == "__main__":
    M = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    print("Hungarian families H_n, n = floor(2/3 2^m):")
    for m in range(2, M + 1):
        n = (2 ** (m + 1) - (1 if m % 2 else 2)) // 3
        F = hungarian(m, n)
        sep, k, r = literal(F)
        phi, nM, nP = lattice_phi(F)
        avg = sum(bin(A).count("1") for A in F) / k
        print(f"  m={m:2d} |F|={n:5d} |U|={k:2d} separating={sep} avg_freq-|F|/2={avg - n/2:+.4f} literal_ratio={r:.6f} best_P_ratio={phi:.6f} (|M|={nM},|P|={nP})")
    print("Hungarian initial segments of every length n (m = ceil(log2 n)), minimum over n of the best-P ratio, non-Boolean only:")
    for m in range(2, min(M, 9) + 1):
        best = None
        for n in range(2 ** (m - 1) + 1, 2 ** m):
            F = hungarian(m, n)
            phi, nM, nP = lattice_phi(F)
            if best is None or phi < best[0]: best = (phi, n, nM, nP)
        print(f"  m={m}: min best-P ratio {best[0]:.6f} at n={best[1]} (|M|={best[2]},|P|={best[3]})")
    print("Duffus-Sands families:")
    for t in range(1, 4):
        V = (1 << (2 * t)) - 1
        F = list(range(V + 1))
        w = 0
        for i in range(2 ** t):
            w |= 1 << (2 * t + i); F.append(V | w)
        sep, k, r = literal(F); phi, nM, nP = lattice_phi(F)
        print(f"  t={t} |F|={len(F)} |U|={k} separating={sep} literal_ratio={r:.6g} best_P_ratio={phi:.6g}")
    print("Leck-Roberts-Simpson U_k (first k 2-sets in colex order, closed, with empty set):")
    pairs = sorted(combinations(range(8), 2), key=lambda p: (1 << p[0]) | (1 << p[1]))
    for k in range(1, 22):
        gens = [(1 << a) | (1 << b) for a, b in pairs[:k]]
        F = closure(gens)
        sep, kk, r = literal(F); phi, nM, nP = lattice_phi(F)
        print(f"  k={k:2d} |F|={len(F):4d} |U|={kk} separating={sep} literal_ratio={r:.6f} best_P_ratio={phi:.6f} (|M|={nM},|P|={nP})")
