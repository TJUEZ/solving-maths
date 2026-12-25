"""Exact checks for the three-deck statistics of Ekhad-Zeilberger, arXiv:1710.10344.

DP over words with n letters each of 1,2,3; compares with the values used in the proof.
Second method: brute force over all words for n<=3.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from math import factorial

def dist(n):
    layer = {(0, 0, 0): Counter({(0, 0, 0): 1})}
    for _ in range(3 * n):
        new = {}
        for (a, b, c), d in layer.items():
            for k, step in enumerate(((b, 0, -c), (-a, c, 0), (0, -b, a))):
                t = [a, b, c]; t[k] += 1
                if t[k] > n: continue
                e = new.setdefault(tuple(t), Counter())
                for (x, y, z), m in d.items():
                    e[x + step[0], y + step[1], z + step[2]] += m
        layer = new
    return layer[n, n, n]

def brute(n):
    out = Counter()
    for w in set(permutations([1] * n + [2] * n + [3] * n)):
        def s(p, q):
            return sum((w[i] == p and w[j] == q) - (w[i] == q and w[j] == p)
                       for i in range(3 * n) for j in range(i + 1, 3 * n))
        out[s(2, 1), s(3, 2), s(1, 3)] += 1
    return out

for n in (1, 2, 3):
    assert dist(n) == brute(n)
known = [0, 0, 15, 39, 5196, 32115, 2093199]
for n in range(1, 8):
    d = dist(n); N = sum(d.values())
    assert N == factorial(3 * n) // factorial(n) ** 3
    E = lambda f: F(sum(m * f(*v) for v, m in d.items()), N)
    assert E(lambda x, y, z: x) == 0
    assert E(lambda x, y, z: x * x) == F(n * n * (2 * n + 1), 3)
    assert E(lambda x, y, z: x * y) == -F(n ** 3, 3)
    assert E(lambda x, y, z: (x + y + z) ** 2) == n * n
    bets = sum(m for (x, y, z), m in d.items() if min(x, y, z) > 0)
    assert bets == known[n - 1]
    print(n, 'ok; sucker bets', bets, 'prob*n =', float(F(bets, N) * n))
