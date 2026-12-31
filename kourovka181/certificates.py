# certificates.py -- self-contained (pure Python, no numpy/sympy) verification of the three
# counterexamples to statements in Amiri, arXiv:2002.11455v18 (= JPAA 228 (2024) 107632), Section 2.
#   (1) Lemma "jai" (ii)          : C_18, d = 6, p = 2
#   (2) Theorem "main3341"        : G = SL(2,3), p = 2, B = B_2 = {-1}, d = 3
#   (3) Theorem "main33"          : G = A_4, d = 6 = exp(A_4)   (also A_5, d = 30)
# Cyclic group C_n is modelled as Z/n (additive); C_k = <n/k> is its subgroup of order k.
from math import gcd
from itertools import combinations, permutations


def ordZ(a, n):
    return n // gcd(a, n)


def sub(n, k):  # subgroup C_k of Z/n
    return sorted({(n // k) * i % n for i in range(k)})


print('=== (1) Lemma jai (ii): n = 18, d = 6, p = 2, d/p = 3 ===')
n, d = 18, 6
C3 = sub(n, 3)
x, y = 1, 9
print('o(x) =', ordZ(x, n), ' o(y) =', ordZ(y, n), ' d_p = 2 divides gcd =', gcd(ordZ(x, n), ordZ(y, n)))
cx = sorted((x + c) % n for c in C3)
cy = sorted((y + c) % n for c in C3)
print('x C_3 =', cx, 'orders', [ordZ(a, n) for a in cx])
print('y C_3 =', cy, 'orders', [ordZ(a, n) for a in cy])


def amiri_exp_order(z, n, d):
    # o( z^{ o(z C_d) } ) = gcd(o(z), d)
    return gcd(ordZ(z, n), d)


# T = three elements of order 6 of C_3 x C_6 (any group with >= 3 elements of order 6 works)
T = [(a, b) for a in range(3) for b in range(6) if (3 // gcd(a, 3)) * (6 // gcd(b, 6)) // gcd(3 // gcd(a, 3), 6 // gcd(b, 6)) == 6][:3]
oT = [6, 6, 6]
beta = dict(zip(T, cx))
print('hypothesis o(t) | o(beta(t)^{o(beta(t)C_d)}):', all(6 % 1 == 0 and amiri_exp_order(beta[t], n, d) % 6 == 0 for t in T))
ok_any = False
for f in permutations(cy):
    fmap = dict(zip(cx, f))
    if all(amiri_exp_order(fmap[beta[t]], n, d) % 6 == 0 for t in T):
        ok_any = True
print('some bijection f: xC_3 -> yC_3 satisfies the conclusion of (ii):', ok_any, '  (expected False)')
print('also: line 307 claims o(xh) = lcm(o(x),o(h)) in C_6; x=1 (order 6), h=2 (order 3): o(x+h) =', ordZ(3, 6), '!= 6')

print()
print('=== (2) Theorem main3341: G = SL(2,3), p = 2, B = {-1}, d = 3 ===')
P = 3


def mm(A, B):
    a, b, c, e = A
    f, g, h, k = B
    return ((a * f + b * h) % P, (a * g + b * k) % P, (c * f + e * h) % P, (c * g + e * k) % P)


SL = [(a, b, c, e) for a in range(3) for b in range(3) for c in range(3) for e in range(3) if (a * e - b * c) % 3 == 1]
I2 = (1, 0, 0, 1)


def ordM(A):
    k, X = 1, A
    while X != I2:
        X = mm(X, A)
        k += 1
    return k


def powM(A, k):
    X = I2
    for _ in range(k):
        X = mm(X, A)
    return X


minus1 = (2, 0, 0, 2)
print('|SL(2,3)| =', len(SL), ' elements of order 2:', [A for A in SL if ordM(A) == 2])
# Sol(B, 3, G) = {x : x^m in B for some m | 3}
Sol = [A for A in SL if any(powM(A, m) == minus1 for m in (1, 3))]
print('|Sol(B,3,G)| =', len(Sol), ' orders:', sorted(ordZ(0, 1) * 0 + ordM(A) for A in Sol))
N = 24
# usable cosets of C_3 in Z/24: all elements of the coset must have even order
cosets = sorted({tuple(sorted((u + c) % N for c in sub(N, 3))) for u in range(N)})
usable = [cs for cs in cosets if all(ordZ(a, N) % 2 == 0 for a in cs)]
best = max(sum(1 for cs in X for a in cs if ordZ(a, N) % 3 == 0) for X in combinations(usable, 3))
print('cosets of C_3 in C_24 with all orders even:', len(usable),
      '; max number of elements of order divisible by 3 in a union of 3 of them:', best,
      '; needed (elements of order 6 in Sol):', sum(1 for A in Sol if ordM(A) == 6))

print()
print('=== (3) Theorem main33: G = A_4, d = 6 ===')


def pmul(p, q):  # apply p then q
    return tuple(q[p[i]] for i in range(4))


def even(p):
    s, seen = 0, set()
    for i in range(4):
        if i in seen:
            continue
        j, L = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            L += 1
        s += L - 1
    return s % 2 == 0


A4 = [p for p in permutations(range(4)) if even(p)]


def ordP(p):
    k, X = 1, p
    while X != tuple(range(4)):
        X = pmul(X, p)
        k += 1
    return k


from collections import Counter
print('orders in A_4:', sorted(Counter(ordP(p) for p in A4).items()))
n = 12
LG21 = [p for p in A4 if ordP(p) in (2, 6)]   # Sol(B_2, 3, A_4)
LG31 = [p for p in A4 if ordP(p) == 3]        # Sol(B_3, 1, A_4)
LC21 = [a for a in range(n) if ordZ(a, n) in (2, 6)]   # C_3 (C_2 \ C_1) in C_12
LC31 = [a for a in range(n) if ordZ(a, n) == 3]        # C_1 (C_3 \ C_1)
print('|L^G_(2,1)| =', len(LG21), ' |L^C_(2,1)| =', len(LC21), ' -> (2) and (3): image of the involutions = L^C_(2,1)')
print('|L^G_(3,1)| =', len(LG31), ' |L^C_(3,1)| =', len(LC31), ' -> (2): L^C_(3,1) inside image of the order-3 elements')
avail = [a for a in range(n) if a != 0 and a not in LC21 and ordZ(a, n) % 3 == 0]
print('elements of C_12 available for the 8 elements of order 3:', avail, '(', len(avail), '< 8 )  => main33 is false')
