# explore4.py -- criterion (Y_p): y-organisation with induction for y != 1 (sharp class terms |Y|*Phi_{h'_Y})
# and only the inductive bound Phi_{n'}(L_1) for y = 1.  (Coordinator's approach, sharpened.)
import sys
from collections import Counter
sys.path.insert(0, '.')
from fglib import *
from groups_list import build
from amiri_checks import Info
from explore2 import covers
from explore3 import weights_YE

if __name__ == '__main__':
    maxn = int(sys.argv[1]) if len(sys.argv) > 1 else 1100
    out = open('explore4.log', 'w')
    for G in build(maxn=maxn):
        I = Info(G)
        dem = {f: phi(f) for f in divisors(G.n)}
        r = {}
        for p in I.primes:
            w = weights_YE(I, p)
            nq = G.n // ppart(G.n, p)
            for e1 in divisors(nq):
                w[e1] = phi(e1)          # replace exact y=1 term by the inductive bound
            r[p] = covers(dict(w), dem)
        s = '%-22s n=%5d  Y_p: %s' % (G.name, G.n, r)
        print(s); out.write(s + '\n')
