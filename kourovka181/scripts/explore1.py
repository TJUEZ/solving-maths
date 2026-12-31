# explore1.py -- candidate intermediate statements for a proof of Kourovka 18.1.
#  (a) G <= prod_p Syl_p(G)   (domination of order multisets, Hall condition)
#  (b) p-marginal: #{x in G : o(x)_p <= p^j} >= n_{p'} * #{y in P : o(y) <= p^j}
#  (c) tight up-sets of 18.1 itself (A_G(U) = A_C(U)), and the max ratio A_G(U)/A_C(U)
import sys, time, itertools
from collections import Counter
sys.path.insert(0, '.')
from fglib import *
from groups_list import build
from amiri_checks import hall_ok, cyclic_counts, Info


def sylow_order_counts(I, p):
    """order counts of a Sylow p-subgroup: generate from p-elements greedily."""
    G = I.G
    n = I.n
    np_ = ppart(n, p)
    # grow a p-subgroup by adding p-elements normalizing... simple approach: BFS closure
    pel = [x for x in range(n) if ppart(I.o[x], p) == I.o[x]]
    S = {0}
    import random
    random.seed(1)
    while len(S) < np_:
        # try adding a p-element x such that <S, x> is a p-group
        best = None
        for x in pel:
            if x in S:
                continue
            # closure
            T = set(S)
            frontier = [x]
            T.add(x)
            ok = True
            while frontier:
                y = frontier.pop()
                for s in list(T):
                    for z in (int(G.T[y, s]), int(G.T[s, y])):
                        if z not in T:
                            T.add(z)
                            frontier.append(z)
                            if len(T) > np_:
                                ok = False
                                break
                    if not ok:
                        break
                if not ok:
                    break
            if ok and np_ % len(T) == 0:
                best = T
                break
        if best is None:
            raise RuntimeError('sylow growth failed')
        S = best
    return Counter(I.o[x] for x in S)


def product_counts(cs):
    res = Counter({1: 1})
    for c in cs:
        new = Counter()
        for a, x in res.items():
            for b, y in c.items():
                new[lcm(a, b)] += x * y
        res = new
    return res


def upsets_slack(gc, n, limit=200000):
    """enumerate up-sets of Div(n) via antichains of minimal elements (small n only)."""
    D = divisors(n)
    cc = cyclic_counts(n)
    # enumerate down-sets L by recursion over D in increasing order (L down-closed)
    res = []
    Dset = D
    best = (10 ** 9, None)
    cnt = 0

    def rec(i, L):
        nonlocal best, cnt
        if cnt > limit:
            return
        if i == len(Dset):
            cnt += 1
            U = [e for e in Dset if e not in L]
            if not U or len(U) == len(Dset):
                return
            ag = sum(gc.get(e, 0) for e in U)
            ac = sum(cc[e] for e in U)
            res.append((ac - ag, ag, ac, tuple(sorted(minimal(U)))))
            return
        e = Dset[i]
        # option: e not in L (then multiples not in L either) -- handled by down-closure check
        rec(i + 1, L)
        # option: e in L, allowed only if all divisors of e are in L
        if all((e // p) in L for p in factorize(e)):
            L.add(e)
            rec(i + 1, L)
            L.discard(e)

    def minimal(U):
        Us = set(U)
        return [u for u in U if not any(v != u and u % v == 0 for v in Us)]
    rec(0, set())
    return res, cnt


if __name__ == '__main__':
    maxn = int(sys.argv[1]) if len(sys.argv) > 1 else 1100
    out = open('explore1.log', 'w')

    def log(s):
        print(s)
        out.write(s + '\n')
        out.flush()
    for G in build(maxn=maxn):
        I = Info(G)
        gc = G.order_counts()
        n = G.n
        sy = {}
        for p in I.primes:
            sy[p] = sylow_order_counts(I, p)
        prod = product_counts([sy[p] for p in I.primes])
        a = hall_ok(dict(gc), dict(prod))
        # marginals
        marg_ok = True
        marg_tight = []
        for p in I.primes:
            npp = ppart(n, p)
            nq = n // npp
            j = 0
            while p ** j <= npp:
                lhs = sum(c for e, c in gc.items() if ppart(e, p) <= p ** j)
                rhs = nq * sum(c for e, c in sy[p].items() if e <= p ** j)
                if lhs < rhs:
                    marg_ok = False
                if lhs == rhs and 0 < j and p ** j < npp:
                    marg_tight.append((p, j))
                j += 1
        line = '%-22s n=%5d  G<=prodSyl: %s  marginals: %s tight:%s' % (G.name, n, a, marg_ok, marg_tight)
        if len(divisors(n)) <= 24:
            res, cnt = upsets_slack(gc, n)
            res.sort()
            tight = [r for r in res if r[0] == 0]
            ratio = max(r[1] / r[2] for r in res)
            line += '  #upsets=%d tight=%d maxratio=%.3f tight-gens=%s' % (cnt, len(tight), ratio, [t[3] for t in tight[:6]])
        log(line)
