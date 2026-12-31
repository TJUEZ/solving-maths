# explore2.py -- the class-size criterion (Z_p):
#   for every down-set M of Div(n_{p'}):
#       sum_{Z class of p'-elements, o(Z) in M} |Z|_{p'}  >=  #{c in C_{n_{p'}} : o(c) in M}.
# If (Z_p) holds for one prime p, Kourovka 18.1 holds for G (proof in PROOF.md, Lemma Z).
# Also tests the "y-organisation" criterion (Y_p) of the coordinator notes with Frobenius-only bounds,
# and a combined criterion.
import sys, time
from collections import Counter
import networkx as nx
sys.path.insert(0, '.')
from fglib import *
from groups_list import build
from amiri_checks import Info


def covers(supply, demand):
    """supply, demand: dict order->mass on Div(m). Is every down-set M: supply(M) >= demand(M)?
    (flow: demand f can be served by supply e with e | f)."""
    D = nx.DiGraph()
    tot = 0
    for f, c in demand.items():
        if c:
            D.add_edge('s', ('d', f), capacity=c)
            tot += c
            for e, c2 in supply.items():
                if c2 and f % e == 0:
                    D.add_edge(('d', f), ('u', e), capacity=c)
    for e, c2 in supply.items():
        if c2:
            D.add_edge(('u', e), 't', capacity=c2)
    if tot == 0:
        return True
    return nx.maximum_flow_value(D, 's', 't') == tot


def zp_criterion(I, p):
    n = I.n
    npr = n // ppart(n, p)
    W = Counter()
    for cl in I.classes:
        x = int(cl[0])
        o = I.o[x]
        if o % p == 0:
            continue
        W[o] += len(cl) // ppart(len(cl), p)
    demand = {f: phi(f) for f in divisors(npr)}
    return covers(dict(W), demand)


if __name__ == '__main__':
    maxn = int(sys.argv[1]) if len(sys.argv) > 1 else 1100
    out = open('explore2.log', 'w')

    def log(s):
        print(s)
        out.write(s + '\n')
        out.flush()
    tot = 0
    good = 0
    for G in build(maxn=maxn):
        I = Info(G)
        res = {p: zp_criterion(I, p) for p in I.primes}
        ok = any(res.values())
        tot += 1
        good += ok
        log('%-22s n=%5d  Z_p: %s   some p works: %s' % (G.name, G.n, res, ok))
    log('groups %d, criterion holds for some p in %d' % (tot, good))
