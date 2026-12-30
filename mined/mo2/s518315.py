"""MO 518315: search for REDUCIBLE f in Z[x], deg f >= 2, f(0) != 0, with an integer a such that
|g(a)| is prime and 1 < |disc(g)| < |g(a)| / |lc(g)|, where g(x) = f(|f(0)| x) / f(0).
Such an f disproves the 'if' direction of the conjectured criterion.

Exactness: write f = f1 * f2 (f1, f2 nonconstant, integer coefficients; the content is absorbed).  Then
g(a) = g1(a) g2(a) with g_i(a) = f_i(|c| a) / f_i(0) integers (c = f(0)), so |g(a)| prime forces g_i(a) = +-1 for
some i, i.e. y = |c| a is an integer root of f_i(y) -+ f_i(0) = 0.  These roots are found exactly (rational root
theorem on integer candidates up to the Cauchy bound), so for each f every admissible a is examined.
Usage: python s518315.py H maxdeg
"""
import sys
from fractions import Fraction
from itertools import product


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in small:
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


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def peval(c, x):
    v = 0
    for co in reversed(c):
        v = v * x + co
    return v


def det(M):
    M = [row[:] for row in M]
    n = len(M); d = Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if M[r][i] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != i:
            M[i], M[piv] = M[piv], M[i]; d = -d
        d *= M[i][i]
        for r in range(i + 1, n):
            if M[r][i]:
                f = M[r][i] / M[i][i]
                for c in range(i, n):
                    M[r][c] -= f * M[i][c]
    return d


def resultant(f, g):
    """f, g coefficient lists (low->high), Fractions; Sylvester determinant."""
    m, n = len(f) - 1, len(g) - 1
    N = m + n
    S = []
    for i in range(n):
        row = [Fraction(0)] * N
        for j, co in enumerate(reversed(f)):
            row[i + j] = co
        S.append(row)
    for i in range(m):
        row = [Fraction(0)] * N
        for j, co in enumerate(reversed(g)):
            row[i + j] = co
        S.append(row)
    return det(S)


def disc_abs(g):
    n = len(g) - 1
    dg = [i * g[i] for i in range(1, n + 1)]
    return abs(resultant(g, dg) / g[-1])


def int_roots(c):
    """integer roots of integer polynomial c (low->high), c not identically 0."""
    while c and c[-1] == 0:
        c = c[:-1]
    if len(c) <= 1:
        return set()
    # strip factor x
    roots = set()
    k = 0
    while c[k] == 0:
        k += 1
    if k:
        roots.add(0)
    c = c[k:]
    if len(c) <= 1:
        return roots
    B = 1 + max(abs(x) for x in c[:-1]) // abs(c[-1]) + 1
    a0 = abs(c[0])
    for y in range(1, B + 1):
        if a0 % y == 0:
            for s in (y, -y):
                if peval(c, s) == 0:
                    roots.add(s)
    return roots


def polys(deg, H):
    for coeffs in product(range(-H, H + 1), repeat=deg + 1):
        if coeffs[-1] <= 0 or coeffs[0] == 0:
            continue
        yield list(coeffs)


def main(H, maxdeg):
    hits = []
    tested = 0
    cache = {}
    for d1 in range(1, maxdeg):
        for d2 in range(d1, maxdeg - d1 + 1):
            P1 = list(polys(d1, H)); P2 = list(polys(d2, H)) if d2 != d1 else P1
            for i1, f1 in enumerate(P1):
                for i2, f2 in enumerate(P2):
                    if d1 == d2 and i2 < i1:
                        continue
                    f = pmul(f1, f2)
                    c = f[0]
                    cabs = abs(c)
                    cand = set()
                    for fi in (f1, f2):
                        key = tuple(fi)
                        if key not in cache:
                            r = set()
                            for s in (1, -1):
                                q = fi[:]; q[0] -= s * fi[0]
                                r |= int_roots(q)
                            cache[key] = r
                        for y in cache[key]:
                            if y != 0 and y % cabs == 0:
                                cand.add(y // cabs)
                    if not cand:
                        continue
                    n = len(f) - 1
                    g = [Fraction(f[i] * cabs ** i, c) for i in range(n + 1)]
                    lcg = abs(g[-1])
                    D = None
                    for a in cand:
                        ga = peval(g, Fraction(a))
                        tested += 1
                        if ga.denominator != 1 or not is_prime(abs(ga.numerator)):
                            continue
                        if D is None:
                            D = disc_abs(g)
                        if 1 < D < abs(ga) / lcg:
                            hits.append((f, f1, f2, a, ga, D))
                            print("HIT", f, "=", f1, "*", f2, "a =", a, "g(a) =", ga, "|disc g| =", D, flush=True)
            print(f"done degrees ({d1},{d2}) H={H}; (f,a) candidates tested so far {tested}; hits {len(hits)}", flush=True)
    return hits


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
