# groups_list.py -- the test groups used for the Kourovka 18.1 checks.
from fglib import *


def C(m):
    return cyclic(m)


def X(*gs):
    G = gs[0]
    for H in gs[1:]:
        G = direct_product(G, H)
    return G


def build(maxn=3000, big=False):
    L = []

    def add(f):
        try:
            G = f()
        except Exception as ex:  # noqa
            print('build failed', ex)
            return
        if G.n <= maxn:
            L.append(G)
    # small / solvable
    add(lambda: symmetric(3))
    add(lambda: symmetric(4))
    add(lambda: alternating(4))
    add(lambda: quaternion())
    add(lambda: dicyclic(3))
    add(lambda: dicyclic(5))
    add(lambda: dicyclic(6))
    add(lambda: dihedral(6))
    add(lambda: dihedral(15))
    add(lambda: SL2(3))
    add(lambda: GL2(3))
    add(lambda: X(quaternion(), C(3)))
    add(lambda: X(quaternion(), C(5)))
    add(lambda: X(quaternion(), C(15)))
    add(lambda: X(SL2(3), C(5)))
    add(lambda: X(C(2), C(2), C(3)))
    add(lambda: affine(7, 3))
    add(lambda: affine(7, 6))
    add(lambda: affine(11, 5))
    add(lambda: affine(11, 10))
    add(lambda: affine(13, 3))
    add(lambda: affine(13, 12))
    add(lambda: affine(8, 7))
    add(lambda: affine(9, 8))
    add(lambda: affine(16, 15))
    add(lambda: affine(31, 15))
    add(lambda: X(affine(7, 3), C(2)))
    add(lambda: X(affine(7, 3), C(5)))
    add(lambda: X(affine(5, 4), C(3)))
    add(lambda: semidirect_cyclic(9, 3, 4))
    add(lambda: semidirect_cyclic(9, 6, 2))
    add(lambda: semidirect_cyclic(16, 2, 7))   # SD16
    add(lambda: semidirect_cyclic(16, 2, 9))   # M16
    add(lambda: semidirect_cyclic(21, 3, 4))
    add(lambda: semidirect_cyclic(63, 3, 4))
    add(lambda: X(symmetric(3), symmetric(3)))
    add(lambda: X(symmetric(3), C(5)))
    add(lambda: X(symmetric(4), C(5)))
    add(lambda: X(alternating(4), C(5)))
    add(lambda: X(alternating(4), C(7)))
    add(lambda: X(dicyclic(3), C(5)))
    # non-solvable
    add(lambda: alternating(5))
    add(lambda: symmetric(5))
    add(lambda: SL2(5))
    add(lambda: X(alternating(5), C(2)))
    add(lambda: X(alternating(5), C(3)))
    add(lambda: X(alternating(5), C(4)))
    add(lambda: X(alternating(5), C(5)))
    add(lambda: X(alternating(5), C(6)))
    add(lambda: X(alternating(5), C(7)))
    add(lambda: X(alternating(5), C(2), C(2)))
    add(lambda: X(alternating(5), symmetric(3)))
    add(lambda: X(SL2(5), C(3)))
    add(lambda: X(SL2(5), C(7)))
    add(lambda: X(symmetric(5), C(3)))
    add(lambda: PSL2(7))
    add(lambda: PGL2(7))
    add(lambda: SL2(7))
    add(lambda: X(PSL2(7), C(2)))
    add(lambda: X(PSL2(7), C(3)))
    add(lambda: X(PSL2(7), C(5)))
    add(lambda: PSL2(8))
    add(lambda: PSL2(9))
    add(lambda: PGL2(9))
    add(lambda: PSL2(11))
    add(lambda: PGL2(11))
    add(lambda: PSL2(13))
    add(lambda: PSL2(17))
    add(lambda: PSL2(19))
    add(lambda: PSL2(16))
    add(lambda: SL2(9))
    add(lambda: alternating(6))
    add(lambda: symmetric(6))
    add(lambda: alternating(7))
    if big:
        add(lambda: X(alternating(5), alternating(5)))
        add(lambda: PSL2(23))
        add(lambda: PSL2(25))
        add(lambda: SL2(11))
        add(lambda: SL2(13))
    return L
