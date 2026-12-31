import sys, time
sys.path.insert(0, '.')
from fglib import *
t=time.time()
tests = [symmetric(4), alternating(5), symmetric(5), PSL2(7), PSL2(4), PSL2(5), PSL2(8), PSL2(9), SL2(3), SL2(5), GL2(3), PGL2(5),
         dicyclic(3), quaternion(), dihedral(6), affine(7,3), affine(8,7), semidirect_cyclic(7,3,2), direct_product(alternating(5), cyclic(2))]
for G in tests:
    oc = G.order_counts()
    print(G.name, G.n, sorted(oc.items()), 'classes', len(G.conj_classes()), 'exp', G.exponent())
print('time', time.time()-t)
