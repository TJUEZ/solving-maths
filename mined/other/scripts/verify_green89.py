"""Green 89, majority set: numerical check of the two inequalities used in Green89Majority.lean (no Lean).
1. mean |sum of m signs| >= sqrt(m)/2, exactly from binomials.
2. for random subspaces V of F_2^n: sqrt(m)/2 <= 2k + 2*eps*n, eps = the largest density change over all hyperplanes of V.
"""
import random
from math import comb, sqrt
import itertools

for m in range(1, 400):
    mean = sum(comb(m, i) * abs(m - 2 * i) for i in range(m + 1)) / 2 ** m
    assert mean >= sqrt(m) / 2, m
random.seed(1)
tight = 1e9
tests = 0
for n in (3, 5, 7, 9):
    for _ in range(60):
        basis = []
        for v in (random.randrange(1, 2 ** n) for _ in range(random.randint(1, n))):
            for b in basis:
                v = min(v, v ^ b)
            if v:
                basis.append(v)
        m = len(basis)
        pts = [0]                      # pts[j] = combination of the basis vectors in the bits of j
        for b in basis:
            pts += [p ^ b for p in pts]
        maj = [2 * bin(p).count('1') > n for p in pts]
        dV = sum(maj) / 2 ** m
        eps = 0
        for f in range(1, 2 ** m):     # every hyperplane of V is the kernel of a nonzero functional
            inW = [bin(j & f).count('1') % 2 == 0 for j in range(2 ** m)]
            eps = max(eps, abs(dV - sum(a and w for a, w in zip(maj, inW)) / 2 ** (m - 1)))
        gap = 2 * (n - m) + 2 * eps * n - sqrt(m) / 2
        assert gap >= 0, (n, basis)
        tight = min(tight, gap)
        tests += 1
print('ok', tests, 'subspaces, smallest slack', round(tight, 3))
