# explore3.py -- additive lower bounds for N_G(L) (L a down-set of Div(n)), checked by flows.
#  ZE_p : z-organisation (by p'-part z), Frobenius in C_G(z) for z != 1, EXACT count for z = 1:
#         w(p^j)      = #{x : o(x) = p^j}
#         w(p^j e')   = phi(p^j) * sum_{Z class of p'-elts, o(Z)=e'} |Z|_{p'}      (e' != 1)
#  YE_p : y-organisation (by p-part y), induction on C_G(y) for y != 1, EXACT count for y = 1:
#         w(e')       = #{x : o(x) = e'}                                           (e' | n_{p'})
#         w(p^j e')   = phi(e') * sum_{Y class of p-elts, o(Y)=p^j, e' | |C_G(y)|_{p'}} |Y|   (j >= 1)
#  Z_p  : z-organisation with Frobenius also for z = 1 (w(p^j) = phi(p^j) ... i.e. the class criterion).
# A bound works iff  w(L) >= sum_{e in L} phi(e)  for every down-set L, i.e. iff w covers phi.
import sys
from collections import Counter
sys.path.insert(0, '.')
from fglib import *
from groups_list import build
from amiri_checks import Info
from explore2 import covers


def weights_ZE(I, p, exact_identity=True):
    n = I.n
    npp = ppart(n, p)
    oc = Counter(I.o)
    W = Counter()
    for cl in I.classes:
        x = int(cl[0])
        o = I.o[x]
        if o % p == 0 or o == 1:
            continue
        W[o] += len(cl) // ppart(len(cl), p)
    w = Counter()
    j = 0
    while p ** j <= npp:
        if exact_identity:
            w[p ** j] += oc.get(p ** j, 0)
        else:
            w[p ** j] += phi(p ** j)  # Frobenius-only: class {1} contributes p^l
        for e1, c in W.items():
            w[p ** j * e1] += phi(p ** j) * c
        j += 1
    return w


def weights_YE(I, p):
    n = I.n
    npp = ppart(n, p)
    nq = n // npp
    oc = Counter(I.o)
    w = Counter()
    for e1 in divisors(nq):
        w[e1] += oc.get(e1, 0)
    for cl in I.classes:
        y = int(cl[0])
        o = I.o[y]
        if o == 1 or ppart(o, p) != o:
            continue
        C = I.G.centralizer(y)
        hq = len(C) // ppart(len(C), p)
        for e1 in divisors(hq):
            w[o * e1] += phi(e1) * len(cl)
    return w


if __name__ == '__main__':
    maxn = int(sys.argv[1]) if len(sys.argv) > 1 else 1100
    out = open('explore3.log', 'w')

    def log(s):
        print(s)
        out.write(s + '\n')
        out.flush()
    for G in build(maxn=maxn):
        I = Info(G)
        dem = {f: phi(f) for f in divisors(G.n)}
        r = {}
        for p in I.primes:
            ze = covers(dict(weights_ZE(I, p)), dem)
            ye = covers(dict(weights_YE(I, p)), dem)
            r[p] = ('Z' if ze else '-') + ('Y' if ye else '-')
        log('%-22s n=%5d  %s' % (G.name, G.n, r))
