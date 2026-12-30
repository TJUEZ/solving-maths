# Independent reference for MO 343742 (exact integers, small n).
# Characters by the Murnaghan-Nakayama rule with rim-hook REMOVAL (largest part of mu first), memoized.
# omega_lambda(mu) = (n!/z_mu) * chi_lambda(mu) / chi_lambda(1) is computed exactly (divisibility asserted).
# Prints per n: non-separable count, count separable by exactly one class, whether one class separates all.
# With a dump directory argument it writes "<lambda> <number of separating classes>" lines for comparison.
import sys, math
from functools import lru_cache
from collections import Counter

def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0:
        yield (); return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest

@lru_cache(maxsize=None)
def chi(lam, mu):
    if not mu:
        return 1 if not lam else 0
    r, rest = mu[0], mu[1:]
    k = len(lam)
    beta = [lam[i] + k - 1 - i for i in range(k)]
    S = set(beta)
    total = 0
    for b in beta:
        c = b - r
        if c >= 0 and c not in S:
            h = sum(1 for x in beta if c < x < b)
            nb = sorted([x for x in beta if x != b] + [c], reverse=True)
            newlam = tuple(v for v in (nb[i] - (k - 1 - i) for i in range(k)) if v > 0)
            total += (-1) ** h * chi(newlam, rest)
    return total

def zee(mu):
    z = 1
    for part, a in Counter(mu).items():
        z *= part ** a * math.factorial(a)
    return z

def conj(lam):
    return tuple(sum(1 for x in lam if x > i) for i in range(lam[0])) if lam else ()

def run(n, dumpdir=None):
    lams = list(partitions(n)); mus = list(partitions(n))
    dim = {l: chi(l, (1,) * n) for l in lams}
    assert sum(d * d for d in dim.values()) == math.factorial(n)
    sep = Counter(); universal = []
    for mu in mus:
        csize = math.factorial(n) // zee(mu)
        col = {}
        for l in lams:
            num = csize * chi(l, mu)
            assert num % dim[l] == 0
            col[l] = num // dim[l]
        # conjugation symmetry check: omega_{l'}(mu) = sign(mu) omega_l(mu)
        sgn = (-1) ** (n - len(mu))
        for l in lams:
            assert col[conj(l)] == sgn * col[l]
        cnt = Counter(col.values())
        u = [l for l in lams if cnt[col[l]] == 1]
        for l in u: sep[l] += 1
        if len(u) == len(lams): universal.append(mu)
    nsep0 = sum(1 for l in lams if sep[l] == 0)
    nsep1 = sum(1 for l in lams if sep[l] == 1)
    print(f"n={n} partitions={len(lams)} non_separable={nsep0} separable_by_exactly_one_class={nsep1} "
          f"universal_classes={len(universal)} first_universal={universal[0] if universal else None}")
    if dumpdir:
        with open(f"{dumpdir}/ref_{n}.txt", "w") as f:
            for l in lams:
                f.write("(" + ",".join(map(str, l)) + f") {sep[l]}\n")

if __name__ == "__main__":
    N = int(sys.argv[1]); dumpdir = sys.argv[2] if len(sys.argv) > 2 else None
    for n in range(1, N + 1):
        run(n, dumpdir)
