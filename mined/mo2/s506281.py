"""MO 506281: search for primitive weird numbers divisible by the cube of an odd prime, in the two
two-odd-prime families
   Form A:  n = 2^k p^3 q   (p < q primes)    q in the window forced by primitivity
   Form B:  n = 2^k p q^3   (p < q primes)    q essentially forced by primitivity
For n = 2^k * m (m odd) every proper divisor must be deficient (primitive abundant) and n must not be
pseudoperfect.  Writing A = sigma(n) - 2n, n is pseudoperfect iff A = sum_{d | m} t_d d with 0 <= t_d <= 2^(k+1)-1
(the binary chains 2^i d).  This is decided exactly by DFS over the odd divisors <= A.
Deficiency of the maximal proper divisors n/2, n/p, n/q suffices (divisors of deficient numbers are deficient).
Usage: python3 s506281.py kmin kmax workers
"""
import sys
from multiprocessing import Pool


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


def sigma_pp(p, e):
    return (p ** (e + 1) - 1) // (p - 1)


def sigma_fac(fac):
    s = 1
    for p, e in fac.items():
        s *= sigma_pp(p, e)
    return s


def value(fac):
    v = 1
    for p, e in fac.items():
        v *= p ** e
    return v


def deficient(fac):
    return sigma_fac(fac) < 2 * value(fac)


def representable(A, odd_divs, T, budget=[0]):
    """Is A = sum t_d d with 0 <= t_d <= T over odd divisors d (all <= A)?  Exact DFS."""
    ds = sorted(d for d in odd_divs if d <= A)
    pref = [0]
    for d in ds:
        pref.append(pref[-1] + T * d)

    def rec(j, R):
        if R == 0:
            return True
        if j == 0 or R > pref[j]:
            return False
        d = ds[j - 1]
        tmax = min(T, R // d)
        tmin = max(0, -(-(R - pref[j - 1]) // d))
        for t in range(tmax, tmin - 1, -1):
            budget[0] += 1
            if rec(j - 1, R - t * d):
                return True
        return False
    return rec(len(ds), A)


def odd_divisors(fac):
    divs = [1]
    for p, e in fac.items():
        if p == 2:
            continue
        divs = [d * p ** i for d in divs for i in range(e + 1)]
    return divs


def check(fac):
    """fac: dict prime->exp for n.  Return (primitive_abundant, weird)."""
    n = value(fac)
    s = sigma_fac(fac)
    if s <= 2 * n:
        return False, False
    for p in fac:
        f2 = dict(fac); f2[p] -= 1
        if f2[p] == 0:
            del f2[p]
        if not deficient(f2):
            return False, False
    A = s - 2 * n
    k = fac.get(2, 0)
    T = 2 ** (k + 1) - 1
    return True, not representable(A, odd_divisors(fac), T)


def primes_between(a, b):
    """primes in (a, b] by segmented sieve."""
    import math
    b = int(b)
    if b <= a:
        return []
    lim = int(math.isqrt(b)) + 1
    base = bytearray([1]) * (lim + 1); base[0:2] = b'\x00\x00'
    for i in range(2, int(lim ** 0.5) + 1):
        if base[i]:
            base[i * i::i] = bytearray(len(base[i * i::i]))
    seg = bytearray([1]) * (b - a)
    for p in range(2, lim + 1):
        if base[p]:
            start = max(p * p, ((a + 1 + p - 1) // p) * p)
            seg[start - a - 1::p] = bytearray(len(seg[start - a - 1::p]))
    return [a + 1 + i for i in range(b - a) if seg[i] and a + 1 + i >= 2]


def work_k(k):
    P = 2 ** (k + 1)
    T = P - 1
    out = {'k': k, 'A_pa': 0, 'A_weird': [], 'B_pa': 0, 'B_weird': [], 'p_count': 0}
    ps = primes_between(P, 2 * P + 2 * int(P ** 0.5) + 10)
    out['p_count'] = len(ps)
    for p in ps:
        S3 = 1 + p + p * p + p ** 3
        # ---- Form A: n = 2^k p^3 q, q > p prime ----
        D = p ** 3 - T * (1 + p + p * p)          # 2b - sigma(b) for b = 2^k p^3 (b/q must be deficient)
        if D > 0:
            E = p * p - T * (1 + p)               # 2(b/p) - sigma(b/p) for b/p = 2^k p^2
            qhi = (T * S3 - 1) // D               # abundance: q < T*S3/D
            qlo = (T * (1 + p + p * p)) // E + 1   # n/p deficient: q > T(1+p+p^2)/E
            qlo = max(qlo, p + 1)
            for q in range(qlo, qhi + 1):
                if q % 2 == 0 or not is_prime(q):
                    continue
                fac = {2: k, p: 3, q: 1}
                pa, w = check(fac)
                if pa:
                    out['A_pa'] += 1
                    if w:
                        out['A_weird'].append((k, p, q))
        # ---- Form B: n = 2^k p q^3, q > p prime ----
        # b = 2^k p deficient with alpha = sigma(b)/b; need s2(q) < 2/alpha < s3(q)
        sb = T * (p + 1); b = 2 ** k * p
        if 2 * b > sb:
            # 2/alpha - 1 = (2b - sb)/sb = x ; need 1/q + 1/q^2 < x < 1/q+1/q^2+1/q^3 ; q ~ 1/x
            num, den = 2 * b - sb, sb
            q0 = den // num
            for q in range(max(q0 - 3, p + 1), q0 + 4):
                if q % 2 == 0 or not is_prime(q):
                    continue
                fac = {2: k, p: 1, q: 3}
                pa, w = check(fac)
                if pa:
                    out['B_pa'] += 1
                    if w:
                        out['B_weird'].append((k, p, q))
    return out


if __name__ == "__main__":
    kmin, kmax, w = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    # sanity: known pwn with square: 2^6*137^2*1931 must be primitive weird (form with exponent 2)
    print("sanity 2^6*137^2*1931:", check({2: 6, 137: 2, 1931: 1}), " 70:", check({2: 1, 5: 1, 7: 1}),
          " 2^10*2081^2*129083:", check({2: 10, 2081: 2, 129083: 1}), " 12:", check({2: 2, 3: 1}), flush=True)
    with Pool(w) as pool:
        for out in pool.imap(work_k, range(kmin, kmax + 1)):
            print(out, flush=True)
