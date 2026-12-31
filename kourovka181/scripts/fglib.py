# fglib.py -- small finite-group toolkit for the Kourovka 18.1 checks.
# Groups are built by BFS closure from generators (permutation tuples or any
# hashable elements with a multiplication function); we then build the full
# Cayley table T[i, j] = index(e_i * e_j) with numpy.
import numpy as np
from math import gcd
from functools import reduce
from collections import Counter, deque


def lcm(a, b):
    return a * b // gcd(a, b)


def factorize(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def divisors(n):
    ds = [1]
    for p, a in factorize(n).items():
        ds = [d * p ** k for d in ds for k in range(a + 1)]
    return sorted(ds)


def phi(n):
    r = n
    for p in factorize(n):
        r = r // p * (p - 1)
    return r


def ppart(n, p):
    r = 1
    while n % p == 0:
        n //= p
        r *= p
    return r


class FG:
    """Finite group given by its Cayley table."""

    def __init__(self, gens, mul, identity, name='', maxsize=20000):
        self.name = name
        idx = {identity: 0}
        elems = [identity]
        parent = [(-1, -1)]
        q = deque([0])
        rmul = [[None] * len(gens) for _ in range(1)]
        # BFS
        while q:
            i = q.popleft()
            x = elems[i]
            for gi, g in enumerate(gens):
                y = mul(x, g)
                j = idx.get(y)
                if j is None:
                    j = len(elems)
                    idx[y] = j
                    elems.append(y)
                    parent.append((i, gi))
                    rmul.append([None] * len(gens))
                    q.append(j)
                    if len(elems) > maxsize:
                        raise ValueError('group too large')
                rmul[i][gi] = j
        n = len(elems)
        self.n = n
        self.elems = elems
        R = np.array(rmul, dtype=np.int32)  # R[i, g] = index(e_i * g)
        T = np.empty((n, n), dtype=np.int32)
        T[:, 0] = np.arange(n, dtype=np.int32)
        # elements are discovered in BFS order, parents come first
        for k in range(1, n):
            p, g = parent[k]
            T[:, k] = R[T[:, p], g]
        self.T = T
        self.e = 0
        inv = np.empty(n, dtype=np.int32)
        rows, cols = np.nonzero(T == 0)
        inv[rows] = cols
        self.inv = inv
        self._orders = None
        self._classes = None

    # ---------------------------------------------------------------
    @property
    def orders(self):
        if self._orders is None:
            n = self.n
            o = np.zeros(n, dtype=np.int64)
            cur = np.zeros(n, dtype=np.int32)   # x^0
            ar = np.arange(n, dtype=np.int32)
            k = 0
            while (o == 0).any():
                k += 1
                cur = self.T[cur, ar]  # now cur = x^k
                hit = (cur == 0) & (o == 0)
                o[hit] = k
            self._orders = o
        return self._orders

    def power(self, i, k):
        r = 0
        b = i
        while k:
            if k & 1:
                r = self.T[r, b]
            b = self.T[b, b]
            k >>= 1
        return int(r)

    def conj_classes(self):
        if self._classes is None:
            n = self.n
            seen = np.full(n, -1, dtype=np.int64)
            classes = []
            ar = np.arange(n)
            for i in range(n):
                if seen[i] >= 0:
                    continue
                # g^{-1} x g for all g
                c = self.T[self.T[self.inv, i], ar]
                cl = np.unique(c)
                seen[cl] = len(classes)
                classes.append(cl)
            self._classes = classes
            self.class_of = seen
        return self._classes

    def centralizer(self, i):
        return np.nonzero(self.T[i, :] == self.T[:, i])[0]

    def order_counts(self):
        return Counter(int(x) for x in self.orders)

    def exponent(self):
        return reduce(lcm, (int(x) for x in set(self.orders.tolist())), 1)

    def subgroup_table(self, elems):
        """Return an FG for the subgroup consisting of the given element indices."""
        elems = list(int(x) for x in elems)
        if elems[0] != 0:
            elems.remove(0)
            elems = [0] + elems
        pos = {g: k for k, g in enumerate(elems)}
        sub = FG.__new__(FG)
        sub.name = self.name + '_sub'
        sub.n = len(elems)
        sub.elems = elems
        ea = np.array(elems)
        mp = np.full(self.n, -1, dtype=np.int32)
        mp[ea] = np.arange(len(elems), dtype=np.int32)
        sub.T = mp[self.T[np.ix_(ea, ea)]]
        assert (sub.T >= 0).all(), 'not closed'
        sub.e = 0
        inv = np.empty(sub.n, dtype=np.int32)
        rows, cols = np.nonzero(sub.T == 0)
        inv[rows] = cols
        sub.inv = inv
        sub._orders = None
        sub._classes = None
        return sub


# ------------------------------------------------------------------
# constructions

def perm_mul(a, b):
    # (a*b)(k) = b(a(k))  -- apply a first, then b (right action)
    return tuple(b[x] for x in a)


def perm_group(gens, N=None, name=''):
    gens = [tuple(g) for g in gens]
    N = len(gens[0])
    return FG(gens, perm_mul, tuple(range(N)), name=name)


def cycles_to_perm(cycles, N):
    p = list(range(N))
    for c in cycles:
        for k in range(len(c)):
            p[c[k]] = c[(k + 1) % len(c)]
    return tuple(p)


def cyclic(m):
    return perm_group([tuple((k + 1) % m for k in range(m))], name='C%d' % m) if m > 1 else trivial()


def trivial():
    return FG([()], lambda a, b: (), (), name='C1')


def symmetric(m):
    if m == 1:
        return trivial()
    gens = [cycles_to_perm([[0, 1]], m), cycles_to_perm([list(range(m))], m)]
    return perm_group(gens, name='S%d' % m)


def alternating(m):
    gens = [cycles_to_perm([[0, 1, k]], m) for k in range(2, m)]
    return perm_group(gens, name='A%d' % m)


def dihedral(m):  # order 2m
    r = tuple((k + 1) % m for k in range(m))
    s = tuple((-k) % m for k in range(m))
    return perm_group([r, s], name='D%d' % (2 * m))


def direct_product(G, H, name=None):
    """Direct product via abstract pairs using Cayley tables."""
    TG, TH = G.T, H.T
    nG, nH = G.n, H.n
    P = FG.__new__(FG)
    P.name = name or '%s x %s' % (G.name, H.name)
    P.n = nG * nH
    # index (g, h) -> g * nH + h
    gi = np.repeat(np.arange(nG), nH)
    hi = np.tile(np.arange(nH), nG)
    P.T = (TG[np.ix_(gi, gi)] * nH + TH[np.ix_(hi, hi)]).astype(np.int32)
    P.e = 0
    inv = np.empty(P.n, dtype=np.int32)
    rows, cols = np.nonzero(P.T == 0)
    inv[rows] = cols
    P.inv = inv
    P.elems = list(range(P.n))
    P._orders = None
    P._classes = None
    return P


def from_mul(gens, mul, identity, name=''):
    return FG(gens, mul, identity, name=name)


# ---- finite fields -------------------------------------------------
class GF:
    """GF(p^k) with elements as ints 0..q-1 (base-p digits = poly coeffs)."""
    IRR = {4: (2, [1, 1, 1]), 8: (2, [1, 1, 0, 1]), 16: (2, [1, 1, 0, 0, 1]),
           9: (3, [2, 2, 1]), 27: (3, [1, 2, 0, 1]), 25: (5, [2, 4, 1]),
           32: (2, [1, 0, 1, 0, 0, 1]), 49: (7, [3, 6, 1])}  # monic, low->high

    def __init__(self, q):
        self.q = q
        f = factorize(q)
        assert len(f) == 1
        (p, k), = f.items()
        self.p, self.k = p, k
        if k == 1:
            self.add = lambda a, b: (a + b) % p
            self.mul = lambda a, b: (a * b) % p
        else:
            p_, coeffs = GF.IRR[q]
            assert p_ == p and len(coeffs) == k + 1

            def to_poly(a):
                return [(a // p ** i) % p for i in range(k)]

            def from_poly(c):
                return sum((c[i] % p) * p ** i for i in range(k))
            addt = [[from_poly([x + y for x, y in zip(to_poly(a), to_poly(b))]) for b in range(q)] for a in range(q)]

            def pmul(a, b):
                A, B = to_poly(a), to_poly(b)
                r = [0] * (2 * k - 1)
                for i in range(k):
                    for j in range(k):
                        r[i + j] += A[i] * B[j]
                for d in range(2 * k - 2, k - 1, -1):
                    c = r[d] % p
                    if c:
                        for i in range(k + 1):
                            r[d - k + i] -= c * coeffs[i]
                return from_poly(r[:k])
            mult = [[pmul(a, b) for b in range(q)] for a in range(q)]
            self.add = lambda a, b: addt[a][b]
            self.mul = lambda a, b: mult[a][b]
        self.neg = {a: next(b for b in range(q) if self.add(a, b) == 0) for a in range(q)}
        self.invs = {a: next(b for b in range(1, q) if self.mul(a, b) == 1) for a in range(1, q)}
        # primitive element
        for g in range(1, q):
            x, o = g, 1
            while x != 1:
                x = self.mul(x, g)
                o += 1
            if o == q - 1:
                self.prim = g
                break
        # check field axioms quickly (multiplicative group cyclic of order q-1)
        assert hasattr(self, 'prim')


def mat_mul(F, A, B):
    a, b, c, d = A
    e, f, g, h = B
    ad, ml = F.add, F.mul
    return (ad(ml(a, e), ml(b, g)), ad(ml(a, f), ml(b, h)), ad(ml(c, e), ml(d, g)), ad(ml(c, f), ml(d, h)))


def _normalize_scalar(F, M, scalars):
    # canonical representative of M * scalars (smallest tuple)
    best = None
    for s in scalars:
        X = tuple(F.mul(s, x) for x in M)
        if best is None or X < best:
            best = X
    return best


def SL2(q):
    F = GF(q)
    w = F.prim
    gens = [(1, 1, 0, 1), (0, 1, F.neg[1], 0), (w, 0, 0, F.invs[w])]
    return FG(gens, lambda A, B: mat_mul(F, A, B), (1, 0, 0, 1), name='SL(2,%d)' % q)


def GL2(q):
    F = GF(q)
    w = F.prim
    gens = [(1, 1, 0, 1), (0, 1, F.neg[1], 0), (w, 0, 0, 1)]
    return FG(gens, lambda A, B: mat_mul(F, A, B), (1, 0, 0, 1), name='GL(2,%d)' % q)


def PSL2(q):
    F = GF(q)
    w = F.prim
    scal = [s for s in range(1, q) if F.mul(s, s) == 1]

    def mul(A, B):
        return _normalize_scalar(F, mat_mul(F, A, B), scal)
    gens = [_normalize_scalar(F, g, scal) for g in [(1, 1, 0, 1), (0, 1, F.neg[1], 0), (w, 0, 0, F.invs[w])]]
    return FG(gens, mul, _normalize_scalar(F, (1, 0, 0, 1), scal), name='PSL(2,%d)' % q)


def PGL2(q):
    F = GF(q)
    w = F.prim
    scal = list(range(1, q))

    def mul(A, B):
        return _normalize_scalar(F, mat_mul(F, A, B), scal)
    gens = [_normalize_scalar(F, g, scal) for g in [(1, 1, 0, 1), (0, 1, F.neg[1], 0), (w, 0, 0, 1)]]
    return FG(gens, mul, _normalize_scalar(F, (1, 0, 0, 1), scal), name='PGL(2,%d)' % q)


def affine(q, k):
    """{x -> a x + b : a in subgroup of order k of F_q^*} = C_q^? x| C_k (Frobenius if k>1)."""
    F = GF(q)
    assert (q - 1) % k == 0
    a0 = 1
    for _ in range((q - 1) // k):
        a0 = F.mul(a0, F.prim)
    # elements (a, b): x -> a x + b ; composition (a,b)*(c,d): apply first then second: x -> c(a x + b) + d
    def mul(X, Y):
        a, b = X
        c, d = Y
        return (F.mul(c, a), F.add(F.mul(c, b), d))
    gens = [(1, b) for b in range(1, q)] + [(a0, 0)]
    return FG(gens, mul, (1, 0), name='AGL1(%d)_%d' % (q, k))


def dicyclic(m):
    """Dic_m of order 4m: <a, x | a^{2m}=1, x^2=a^m, x a x^-1 = a^-1>.  elements (i,j) = a^i x^j."""
    M = 2 * m

    def mul(X, Y):
        i, j = X
        k, l = Y
        # a^i x^j a^k x^l = a^{i + (-1)^j k} x^{j+l}
        s = (i + (k if j == 0 else -k)) % M
        t = j + l
        if t == 2:
            s = (s + m) % M
            t = 0
        return (s, t)
    return FG([(1, 0), (0, 1)], mul, (0, 0), name='Dic%d' % (4 * m))


def semidirect_cyclic(m, k, r):
    """C_m x| C_k with generator b acting as a -> a^r (r^k = 1 mod m). elements (i, j) = a^i b^j."""
    assert pow(r, k, m) == 1 % m

    def mul(X, Y):
        i, j = X
        s, t = Y
        # a^i b^j a^s b^t = a^{i + r^j s} b^{j+t}
        return ((i + pow(r, j, m) * s) % m, (j + t) % k)
    return FG([(1, 0), (0, 1)], mul, (0, 0), name='C%d:C%d(r=%d)' % (m, k, r))


def quaternion():
    return dicyclic(2)
