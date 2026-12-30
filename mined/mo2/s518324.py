"""MO 518324: search C(X^n,A^n) + C(Y^n,B^n) = C(Z^n,C^n), n >= 3, 0 < A < X, 0 < B < Y, 0 < C < Z.

A term with bottom 1 is an n-th power (C(X^n,1) = X^n, X unbounded). Write S for the set of terms with bottom >= 2^n.
Cases (p = an n-th power, T = an element of S):
  TT : T1 + T2 = T3           all of S with X^n <= L          exact match via residues mod 3 primes ~2^61, then exact
  pT : X^n + T2 = T3          T2,T3 in S with X^n <= L         T3 - T2 must be an n-th power: residue filter (40 primes q=1 mod n), exact
  Tp : T1 + T2 = Z^n          T1,T2 in S with X^n <= L         same filter on T1 + T2, exact
  pp : X^n + Y^n = T3         T3 in S, T3 <= 10^VMAX           exact, via divisors d = X+Y of T3 (odd n) / via Gaussian-type
                                                               necessary conditions and direct search (n = 4)
  pTp: Z^n - X^n = T2         T2 in S, T2 <= 10^VMAX           exact, via divisors d = Z-X of T2
  ppp: X^n + Y^n = Z^n        impossible (Fermat-Wiles)
Usage: python s518324.py n:L ...   (VMAX fixed below)
"""
import sys, math
from math import lgamma, comb

VMAX = 36
BIGP = [2305843009213693951, 4611686018427387847, 9223372036854775783]


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def binom_mod_small(N, k, q):
    res = 1
    while N or k:
        a, b = N % q, k % q
        if b > a:
            return 0
        res = res * comb(a, b) % q
        N //= q; k //= q
    return res


def iroot(x, n):
    if x < 0:
        return None
    if x < 2:
        return x
    lo, hi = 0, 1 << (x.bit_length() // n + 2)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** n <= x:
            lo = mid
        else:
            hi = mid - 1
    return lo


def is_nth_power(x, n):
    r = iroot(x, n)
    return r is not None and r ** n == x


PRIMES = [p for p in range(2, 200000) if is_prime(p)] if False else None


def primes_upto(N):
    s = bytearray([1]) * (N + 1); s[0:2] = b'\x00\x00'
    for i in range(2, int(N ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(N + 1) if s[i]]


def trial_factor(m, fac, sign):
    d = 2
    while d * d <= m:
        while m % d == 0:
            fac[d] = fac.get(d, 0) + sign
            m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        fac[m] = fac.get(m, 0) + sign


def legendre_factor(N, k, plist=None):
    """factorization of C(N,k) = prod_{i<k} (N-i) / k!  (k small or N-k small)."""
    if k > N - k:
        k = N - k
    fac = {}
    for i in range(k):
        trial_factor(N - i, fac, 1)
        trial_factor(i + 1, fac, -1)
    out = {p: e for p, e in fac.items() if e}
    assert all(e > 0 for e in out.values())
    return out


def divisors_in_window(fac, lo, hi):
    """all divisors d of prod p^e with lo <= d <= hi (DFS with pruning on hi)."""
    items = sorted(fac.items())
    out = []

    def dfs(i, d):
        if i == len(items):
            if d >= lo:
                out.append(d)
            return
        p, e = items[i]
        x = d
        for j in range(e + 1):
            if x > hi:
                break
            dfs(i + 1, x)
            x *= p
    dfs(0, 1)
    return out


def run(n, L):
    Xmax = iroot(L, n)
    plist = primes_upto(max(L, 10))
    facts = []
    for m in BIGP:
        f = [1] * (L + 1)
        for i in range(1, L + 1):
            f[i] = f[i - 1] * i % m
        facts.append(f)

    def bmod(N, k, j):
        m = BIGP[j]; f = facts[j]
        return f[N] * pow(f[k] * f[N - k] % m, m - 2, m) % m

    # primes q = 1 mod n with q > L: C(N,k) mod q is then never forced to 0, so residue filters are meaningful
    smallq = []
    q = L + 1
    while len(smallq) < 24:
        if q % n == 1 and is_prime(q):
            smallq.append(q)
        q += 1
    nth = {q: None for q in smallq}
    sfacts = []
    for q in smallq:
        f = [1] * (L + 1)
        for i in range(1, L + 1):
            f[i] = f[i - 1] * i % q
        sfacts.append(f)
    terms = []
    for X in range(2, Xmax + 1):
        N = X ** n
        for A in range(2, X):
            k = A ** n
            lg = lgamma(N + 1) - lgamma(k + 1) - lgamma(N - k + 1)
            rb = tuple(bmod(N, k, j) for j in range(3))
            rs = tuple(sfacts[i][N] * pow(sfacts[i][k] * sfacts[i][N - k] % q, q - 2, q) % q for i, q in enumerate(smallq))
            terms.append((lg, X, A, rb, rs))
    terms.sort()
    print(f"n={n}: X <= {Xmax} (X^n <= {L}): {len(terms)} terms with bottom >= 2^n", flush=True)
    found = []
    index = {}
    for t in terms:
        index.setdefault(t[3], []).append(t)
    import numpy as np
    nT = len(terms)
    cntTT = cntpT = cntTp = 0
    RB = np.array([[t[3][j] for j in range(3)] for t in terms], dtype=np.uint64)
    RS = np.array([list(t[4]) for t in terms], dtype=np.int64)          # nT x nq
    Q = np.array(smallq, dtype=np.int64)
    TAB = [np.zeros(q, dtype=bool) for q in smallq]
    for i, q in enumerate(smallq):
        TAB[i][np.unique(np.array([pow(x, n, q) for x in range(0, q, 1)], dtype=np.int64))] = True if q < 3000000 else False
    key0 = {}
    for idx_t, t in enumerate(terms):
        key0.setdefault(int(RB[idx_t, 0]), []).append(idx_t)
    keys0 = np.array(sorted(key0), dtype=np.uint64)
    P0 = np.uint64(BIGP[0])
    for i3 in range(nT):
        lg3, X3, A3, rb3, rs3 = terms[i3]
        if i3 > 0:
            d0 = (RB[i3, 0] + P0 - RB[:i3, 0]) % P0
            hit = np.nonzero(np.isin(d0, keys0))[0]
            for i2 in hit:
                X2, A2 = terms[i2][1], terms[i2][2]
                for i1 in key0[int(d0[i2])]:
                    t1 = terms[i1]
                    if comb(t1[1] ** n, t1[2] ** n) + comb(X2 ** n, A2 ** n) == comb(X3 ** n, A3 ** n):
                        found.append(("TT", (t1[1], t1[2]), (X2, A2), (X3, A3))); cntTT += 1
            # pT: T3 - T2 n-th power
            D = (RS[i3] - RS[:i3]) % Q
            ok = np.ones(i3, dtype=bool)
            for i, q in enumerate(smallq):
                ok &= TAB[i][D[:, i]]
                if not ok.any():
                    break
            for i2 in np.nonzero(ok)[0]:
                cntpT += 1
                X2, A2 = terms[i2][1], terms[i2][2]
                d = comb(X3 ** n, A3 ** n) - comb(X2 ** n, A2 ** n)
                if is_nth_power(d, n):
                    found.append(("pT", (X2, A2), (X3, A3)))
        # Tp: T3 + T2 n-th power (i2 <= i3)
        S = (RS[i3] + RS[:i3 + 1]) % Q
        ok = np.ones(i3 + 1, dtype=bool)
        for i, q in enumerate(smallq):
            ok &= TAB[i][S[:, i]]
            if not ok.any():
                break
        for i2 in np.nonzero(ok)[0]:
            cntTp += 1
            X2, A2 = terms[i2][1], terms[i2][2]
            s = comb(X3 ** n, A3 ** n) + comb(X2 ** n, A2 ** n)
            if is_nth_power(s, n):
                found.append(("Tp", (X2, A2), (X3, A3)))
    print(f"  TT/pT/Tp over all pairs: exact TT matches {cntTT}, residue-filter survivors pT {cntpT}, Tp {cntTp}", flush=True)
    # pp and pTp exactly for small terms (independent of L: enumerate all terms <= 10^VMAX)
    small = []
    X = 2
    while True:
        N = X ** n
        if lgamma(N + 1) - lgamma(2 ** n + 1) - lgamma(N - 2 ** n + 1) > VMAX * math.log(10) and X > 2:
            break
        for A in range(2, X):
            k = A ** n
            lg = lgamma(N + 1) - lgamma(k + 1) - lgamma(N - k + 1)
            if lg <= VMAX * math.log(10):
                small.append((X, A))
        X += 1
    pl2 = None
    npp = npTp = 0
    for (X, A) in small:
        N, k = X ** n, A ** n
        T = comb(N, k)
        fac = legendre_factor(N, k, pl2)
        # pp: X'^n + Y'^n = T
        if n % 2 == 1:
            lo = iroot(T, n)          # d = x+y >= T^(1/n)
            hi = iroot(T << (n - 1), n) + 1   # d <= (2^(n-1) T)^(1/n)
            for d in divisors_in_window(fac, max(lo, 2), hi):
                # find x+y=d, x^n+y^n=T, 1 <= y <= x: f(y) = (d-y)^n + y^n decreasing on [1, d/2]
                a, b = 1, d // 2
                if (d - a) ** n + a ** n < T or (d - b) ** n + b ** n > T:
                    continue
                while a < b:
                    m = (a + b) // 2
                    if (d - m) ** n + m ** n > T:
                        a = m + 1
                    else:
                        b = m
                npp += 1
                if (d - a) ** n + a ** n == T:
                    found.append(("pp", (d - a, a), (X, A)))
        else:  # n = 4: x^4 + y^4 = T; every odd prime p | T with p != 1 mod 8 must divide to exponent = 0 mod 4
            ok = all((p % 8 == 1) or p == 2 or e % 4 == 0 for p, e in fac.items())
            if ok:
                npp += 1
                y = 1
                lim = iroot(T // 2, 4) + 1
                if lim < 10 ** 7:
                    while y <= lim:
                        if is_nth_power(T - y ** 4, 4) and T - y ** 4 > 0:
                            found.append(("pp", (iroot(T - y ** 4, 4), y), (X, A)))
                        y += 1
                else:
                    print(f"   pp n=4 survivor too big: C({X}^4,{A}^4)", flush=True)
        # pTp: Z^n - X'^n = T, d = Z - X' divides T, d^n <= T (since Z^n - X^n >= d^n)
        for d in divisors_in_window(fac, 1, iroot(T, n)):
            a, b = 1, 1
            while (b + d) ** n - b ** n < T:
                b *= 2
            while a < b:
                m = (a + b) // 2
                if (m + d) ** n - m ** n < T:
                    a = m + 1
                else:
                    b = m
            npTp += 1
            if (a + d) ** n - a ** n == T:
                found.append(("pTp", (a + d, a), (X, A)))
    print(f"  pp/pTp exact for all {len(small)} terms <= 10^{VMAX}: divisor candidates pp {npp}, pTp {npTp}", flush=True)
    print(f"  n={n}: SOLUTIONS: {found}", flush=True)
    return found


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        n, L = arg.split(':')
        run(int(n), int(L))
